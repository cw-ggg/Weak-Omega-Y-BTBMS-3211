import R5ZHistoryRevisit
/-! 证明树中的每次 copied 都严格退回较早的真正供应列。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i : ℕ} {A B P R T : Stack} {H V F J K G : Forest} {c l : Column}

/-- 内价的宿主可能因在本槽中或其后截断而不同，但在所入非空槽以前的付款完整。 -/
def Shared (w : ℕ) (a b : Column) :=
  b = move w 1 a ∨ ∃ l p H K s t, a = l ++ (p,H)::s ∧
    b = move w 1 l ++ (shiftVal w 1 p,K)::t ∧ H ≠ Tree.empty ∧ K ≠ Tree.empty

abbrev Aligned (w : ℕ) := List.Forall₂ (Shared w)

theorem aligned_map (w : ℕ) (B : Stack) : Aligned w B (B.map (move w 1)) := by
  induction B with
  | nil => exact .nil
  | cons c B ih => exact .cons (.inl rfl) ih

/-- 改动的栈位必是实际经过的费用宿主。记录真实槽和槽内的剩余栈。 -/
def Tied (w z : ℕ) (B U : Stack) (c : Column) (H : Forest) : Prop :=
  ∀ P a Q, B = P ++ a::Q → U[P.length]? ≠ some (move w 1 a) →
    ∃ p K, (p,K) ∈ a ∧ Place (z+P.length+1) K Q c H

theorem tied_map (w z : ℕ) (B : Stack) (c : Column) (H : Forest) : Tied w z B (B.map (move w 1)) c H := by
  rintro P a Q rfl h
  apply False.elim;apply h
  rw [List.getElem?_map,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem tied_enter {a b : Column} (m : (p,F) ∈ a) (h : Place (z+P.length+1) F B c H)
    (k : Tied w (z+P.length+1) B T c H) :
    Tied w z (P ++ [a] ++ B) (P.map (move w 1) ++ [b] ++ T) c H := by
  intro L u R eq ne
  rw [List.append_assoc,List.singleton_append] at eq
  rcases locate eq with ⟨U,rfl,_⟩|⟨rfl,rfl,rfl⟩|⟨U,rfl,rfl⟩
  · apply False.elim;apply ne
    rw [List.map_append,List.map_cons,List.append_assoc,List.append_assoc,List.getElem?_append_right
      (by rw [List.length_map]),List.length_map,Nat.sub_self];rfl
  · exact ⟨_,_,m,h⟩
  rw [show z+(P ++ [a] ++ U).length+1 = z+P.length+1+U.length+1 by simp;omega]
  apply k U u R rfl
  rw [List.getElem?_append_right (by simp : (P.map (move w 1) ++ [b]).length ≤ (P ++ [a] ++ U).length),
    List.length_append,List.length_append,List.length_append,List.length_map,List.length_singleton,
    List.length_singleton,Nat.add_sub_cancel_left] at ne
  exact ne

inductive Origin (w : ℕ) (A : Stack) (V : Forest) : Stack → Column → Forest → Prop where
  | terminal {B : Stack} {c : Column} {H : Forest} :
      H ≤ forest (closeLevel (A ++ B).length c) → Origin w A V B c H
  | retained {B U : Stack} {c : Column} {H J : Forest} :
      Aligned w B U → Tied w A.length B U c H → Place (A.length+1) V U (move w 1 c) J →
      Safe w (A ++ B ++ [c]) J H → Origin w A V B c H
  | copied {P U : Stack} {a c b : Column} {H : Forest} {i : ℕ} :
      (closeLevel (A ++ P).length a)[i]? = some b →
      (∃ p F, (p,F) ∈ a ∧ Place ((A ++ P).length+1) F U c H) → Origin w A V (P ++ [a] ++ U) c H →
      Origin w A V (P ++ [a] ++ added (A ++ P) a (i+1) ++ U.map (move (A ++ P).length (i+1)))
        (move (A ++ P).length (i+1) c) (shift (A ++ P).length (i+1) H)

theorem align_enter {a b : Column} (ab : Shared w a b) (r : Aligned w B T) (P : Stack) :
    Aligned w (P ++ [a] ++ B) (P.map (move w 1) ++ [b] ++ T) := by
  induction P with
  | nil => exact .cons ab r
  | cons d P ih => exact .cons (.inl rfl) ih

theorem Origin.enter {a b : Column} (R : Stack) (m : (q,V) ∈ b)
    (ab : Shared w a b) (ma : (p,F) ∈ a) (pos : Place (A.length+P.length+1) F B c H)
    (v : Origin w (A ++ P ++ [a]) V B c H) :
    Origin w A (forest (P.map (move w 1) ++ b::R)) (P ++ [a] ++ B) c H := by
  induction v with
  | terminal t =>
    apply Origin.terminal
    simpa only [List.append_assoc] using t
  | @retained B U c H J r y t safe =>
    rw [show (A ++ P ++ [a]).length+1 = A.length+1+(P.map (move w 1)).length+1 by simp;omega] at t
    rw [show (A ++ P ++ [a]).length = A.length+P.length+1 by simp;omega] at y
    refine .retained (align_enter ab r P) (tied_enter ma pos y) (inside R m t) ?_
    simpa only [List.append_assoc] using safe
  | @copied Q U d c b' H i h seen _ ih =>
    have y := Origin.copied (A := A) (P := P ++ [a] ++ Q) (U := U) (a := d) (b := b')
      (c := c) (H := H) (i := i) (w := w) (V := forest (P.map (move w 1) ++ b::R))
    have k := revisit_copy Q (A ++ P ++ [a]) _ seen (by
      rw [show (A ++ P ++ [a]).length = A.length+P.length+1 by simp;omega];exact pos)
    rw [show (A ++ P ++ [a]).length = A.length+P.length+1 by simp;omega] at k
    simp only [List.append_assoc] at y h ih seen k ⊢
    exact y h seen (ih k)

theorem Origin.whole (w : ℕ) (l : w ≤ A.length) (v : Place A.length F B c H) :
    Origin w A (shift w 1 F) B c H := by
  apply Origin.retained (aligned_map w B) (tied_map _ _ _ _ _) (v.moveMany l 1)
  intro Y _ h
  exact le_of_not_gt (fun y => h.not_gt ((shift_lt_shift w 1).mpr y))

theorem Origin.empty (w : ℕ) (A B : Stack) (V : Forest) (c : Column) :
    Origin w A V B c Tree.empty := .terminal (empty_le_D3 _)

end R5Z.History
