import R5ZRequests

/- 有限正规树按实际内容比较。指针共享不改变对象的内容。 -/
namespace R5ZTipStruct
def doubleHost : ℕ := 2^25
abbrev Grade := {k : ℕ // k % 2 = 0 ∧ k ≠ doubleHost}
mutual
inductive Tip (X : Type) where
 | dual
 | odd (j : ℕ) (charges : List (ℕ × Packet X)) (high : List (Tree X))
 | even (k : Grade) (body : X) (weak : List (Packet X))
inductive Packet (X : Type) where
 | mk (kids : List (Tree X)) (value : X)
inductive Tree (X : Type) where
 | mk (tip : Tip X) (low : Packet X)
end
variable {X : Type}
mutual
noncomputable def Tip.support (f : X → List ℕ) : Tip X → List ℕ
 | .dual => []
 | .odd _ c h => (c.map (chargeSupport f)).flatten ++ (h.map (Tree.support f)).flatten
 | .even _ _ w => (w.map (Packet.support f)).flatten
noncomputable def chargeSupport (f : X → List ℕ) : ℕ × Packet X → List ℕ
 | (_,p) => Packet.support f p
noncomputable def Packet.support (f : X → List ℕ) : Packet X → List ℕ
 | .mk kids v => (kids.map (Tree.support f)).flatten ++ f v
noncomputable def Tree.support (f : X → List ℕ) : Tree X → List ℕ
 | .mk t l => Tip.support f t ++ Packet.support f l
end

/-- 头的三种标准形。双宿主优先于按偶数解释。 -/
def Tip.k : Tip X → ℕ
  | .dual => doubleHost
  | .odd j _ _ => 2 * j + 1
  | .even i _ _ => i.val

/- 仅沿低孩子下行，在每一棵树的头处停止。 -/
mutual
noncomputable def Packet.walk {A : Type} (get : Tip X → List A) (put : X → List A) :
    Packet X → List A
  | .mk kids x => (kids.map (Tree.walk get put)).flatten ++ put x
noncomputable def Tree.walk {A : Type} (get : Tip X → List A) (put : X → List A) : Tree X → List A
  | .mk t p => get t ++ Packet.walk get put p
end

noncomputable def collect (w : List (Packet X)) :=
  w.flatMap (Packet.walk (fun t => [t]) (fun _ => []))
noncomputable def tails (f : X → List ℕ) (w : List (Packet X)) :=
  w.flatMap (Packet.walk (fun _ => []) f)
noncomputable def zones (f : X → List ℕ) (w : List (Packet X)) := w.flatMap (Packet.support f)

def fresh (s : List ℕ) : ℕ := s.foldr (fun i m => max (i+1) m) 0

theorem fresh_le {s : List ℕ} {m : ℕ} : fresh s ≤ m ↔ ∀ i ∈ s, i < m := by
  induction s with
  | nil => simp [fresh]
  | cons i s ih =>
    change max (i+1) (fresh s) ≤ m ↔ _
    rw [List.forall_mem_cons,← ih]; omega

theorem fresh_eq {s t : List ℕ} (e : ∀ i, i ∈ s ↔ i ∈ t) : fresh s = fresh t := by
  have h (m : ℕ) : fresh s ≤ m ↔ fresh t ≤ m := by simp only [fresh_le,e]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem collect_mem {w : List (Packet X)} {t : Tip X} :
    t ∈ collect w ↔ ∃ p ∈ w, t ∈ p.walk (fun u => [u]) (fun _ => []) := List.mem_flatMap

section
variable [SizeOf X]
theorem walk_small (p : Packet X) (t : Tip X)
    (a : t ∈ p.walk (fun u => [u]) (fun _ => [])) : sizeOf t < sizeOf p := by
  induction n : sizeOf p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases p with
    | mk kids x =>
      rw [Packet.walk,List.append_nil,← List.flatMap_def] at a
      obtain ⟨⟨u,q⟩,b,c⟩ := List.mem_flatMap.mp a
      have d := List.sizeOf_lt_of_mem b
      rw [Tree.mk.sizeOf_spec] at d
      rw [Packet.mk.sizeOf_spec] at n
      rw [Tree.walk,List.singleton_append,List.mem_cons] at c
      rcases c with rfl | e
      · omega
      have := ih (sizeOf q) (by omega) q e rfl
      omega

theorem collect_small {w : List (Packet X)} {t : Tip X} (a : t ∈ collect w) :
    sizeOf t < sizeOf w := by
  obtain ⟨p,b,c⟩ := collect_mem.mp a
  exact (walk_small p t c).trans (List.sizeOf_lt_of_mem b)

theorem walk_split (f : X → List ℕ) (p : Packet X) (i : ℕ) :
    i ∈ p.support f ↔ i ∈ p.walk (fun _ => []) f ∨
      ∃ t ∈ p.walk (fun u => [u]) (fun _ => []), i ∈ t.support f := by
  induction n : sizeOf p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases p with
    | mk kids x =>
      rw [Packet.mk.sizeOf_spec] at n
      simp only [Packet.support,Packet.walk,← List.flatMap_def,List.append_nil,List.mem_append,
        List.mem_flatMap]
      constructor
      · rintro (⟨⟨u,q⟩,a,b⟩|b)
        · have d := List.sizeOf_lt_of_mem a
          rw [Tree.mk.sizeOf_spec] at d
          rw [Tree.support,List.mem_append,ih (sizeOf q) (by omega) q rfl] at b
          rcases b with b | b | ⟨t,c,e⟩
          · exact .inr ⟨u,⟨_,a,by simp [Tree.walk]⟩,b⟩
          · exact .inl (.inl ⟨_,a,by simpa [Tree.walk] using b⟩)
          · exact .inr ⟨t,⟨_,a,by simp [Tree.walk,c]⟩,e⟩
        · exact .inl (.inr b)
      · rintro ((⟨⟨u,q⟩,a,b⟩|b)|⟨t,⟨⟨u,q⟩,a,c⟩,e⟩)
        · have d := List.sizeOf_lt_of_mem a
          rw [Tree.mk.sizeOf_spec] at d
          refine .inl ⟨_,a,?_⟩
          rw [Tree.support,List.mem_append,ih (sizeOf q) (by omega) q rfl]
          exact .inr (.inl (by simpa [Tree.walk] using b))
        · exact .inr b
        · have d := List.sizeOf_lt_of_mem a
          rw [Tree.mk.sizeOf_spec] at d
          refine .inl ⟨_,a,?_⟩
          rw [Tree.support,List.mem_append,ih (sizeOf q) (by omega) q rfl]
          rw [Tree.walk,List.singleton_append,List.mem_cons] at c
          rcases c with rfl|c
          · exact .inl e
          exact .inr (.inr ⟨t,c,e⟩)

theorem zones_split (f : X → List ℕ) (w : List (Packet X)) (i : ℕ) :
    i ∈ zones f w ↔ i ∈ tails f w ∨ ∃ t ∈ collect w, i ∈ t.support f := by
  simp only [zones,tails,collect,List.mem_flatMap,walk_split]
  constructor
  · rintro ⟨p,a,b|⟨t,c,d⟩⟩
    · exact .inl ⟨p,a,b⟩
    exact .inr ⟨t,⟨p,a,c⟩,d⟩
  · rintro (⟨p,a,b⟩|⟨t,⟨p,a,c⟩,d⟩)
    · exact ⟨p,a,.inl b⟩
    exact ⟨p,a,.inr ⟨t,c,d⟩⟩
end
end R5ZTipStruct
