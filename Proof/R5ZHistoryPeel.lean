import R5ZHistoryStrip
/-! 去链先删同层的强制末列，随后只递入当前最后一笔的附高。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {A P R T U : Stack} {p : ℕ} {l : Column} {F B D : Forest}

inductive Peels : Stack → Forest → Forest → Prop where
  | empty {A : Stack} : Peels A Tree.empty Tree.empty
  | flat {A R P : Stack} {p : ℕ} {l : Column} {F : Forest} :
      Strips A R (P ++ [l ++ [(p,F)]]) → Skip (A.length+P.length) F →
      Peels A (forest R) (lastBit P l p F)
  | deep {A R P : Stack} {p : ℕ} {l : Column} {F G : Forest} :
      Strips A R (P ++ [l ++ [(p,F)]]) → ¬Skip (A.length+P.length) F →
      Peels (A ++ P ++ [l ++ [(p,F)]]) F G → Peels A (forest R) (lastBit P l p G)

theorem Peels.nonempty (k : Peels A F B) : F ≠ Tree.empty → B ≠ Tree.empty := by
  cases k with
  | empty => exact id
  | flat | deep => simp [lastBit,forest,Tree.empty]

theorem Peels.keepsSkip {z : ℕ} (k : Peels A F B) (no : ¬Skip z F) : ¬Skip z B := by
  have n := k.nonempty (fun e => no (.inl e))
  cases k with
  | empty => exact no
  | @flat A R P p l F s _ =>
    rintro (u|u)
    · exact n u
    obtain ⟨W,rfl⟩ := s.prefix
    exact no (.inr (by rw [forest,Tree.cols,List.head?_append_of_ne_nil _ (by simp)]; exact u))
  | @deep A R P p l F G s off a =>
    rintro (u|u)
    · exact n u
    obtain ⟨W,rfl⟩ := s.prefix
    cases P with
    | cons => exact no (.inr u)
    | nil =>
      have e : l ++ [(p,G)] = [(z,Tree.empty)] := Option.some.inj u
      have b := List.append_singleton_inj.mp (show l ++ [(p,G)] = [] ++ [(z,Tree.empty)] from e)
      exact a.nonempty (fun y => off (.inl y)) (Prod.mk.inj b.2).2

theorem peels_exist (a : Formed F) (A : Stack) : ∃ B, Peels A F B := by
  induction a generalizing A with
  | @node R nz _ ih =>
    by_cases eq : R = []
    · subst R;exact ⟨_,.empty⟩
    obtain ⟨T,s⟩ := strips A R
    have n := s.nonempty eq
    cases T using List.reverseRecOn with
    | nil => contradiction
    | append_singleton P c =>
      have m : c ∈ R := s.prefix.subset (by simp)
      have u := nz _ m
      cases c using List.reverseRecOn with
      | nil => contradiction
      | append_singleton l v =>
        obtain ⟨p,H⟩ := v
        by_cases t : Skip (A.length+P.length) H
        · exact ⟨_,.flat s t⟩
        obtain ⟨B,k⟩ := ih _ m (p,H) (by simp) (A ++ P ++ [l ++ [(p,H)]])
        exact ⟨_,.deep s t k⟩

theorem same_active {c : Column} (h : Agree A T) : Active A P c → Active T P c := by
  intro k
  have e := ((h.append P).append [c]).public_tail (by simp :
    A.length+P.length < (A ++ P ++ [c]).length) k []
  rw [List.append_nil,h.size] at e; exact e

theorem agree_converse (h : Agree A T) : Agree T A :=
  ⟨h.size.symm,fun i l => (h.common i (l.trans_eq h.size.symm)).symm⟩

theorem same_horizontal {c : Column} (e : Agree A T) (h : Horizontal A P c F) :
    Horizontal T P c F := by
  cases h with
  | off k => exact .off (fun u => k (same_active (agree_converse e) u))
  | on k => rw [e.size];exact .on (same_active e k)

theorem same_close (e : Agree A T) (h : Closes A F B) : Closes T F B := by
  induction h generalizing T with
  | empty => exact .empty
  | flat b y => rw [e.size] at b;exact .flat b (same_horizontal e y)
  | deep b _ y ih =>
    rw [e.size] at b
    exact .deep b (ih ((e.append _).append _)) (same_horizontal e y)

theorem stripped_head {c : Column} (h : Local A R) (s : Strips A R (P ++ [c])) :
    Horizontal A P c (forest R) := by
  have ne : R ≠ [] := by
    intro e
    have t := s.prefix.length_le
    rw [e] at t;simp at t
  have k : Started A R (forest R) := by
    cases R using List.reverseRecOn with
    | nil => contradiction
    | append_singleton => exact start_local h
  obtain ⟨_,_,a,b⟩ := s.restore k
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp a
  exact b

/-- 对任意闭合森林，执行规定的回退后补全，恰取回原森林。 -/
theorem Peels.close (a : Peels A F B) (h : Sealed A F) : Closes A B F := by
  induction a with
  | empty => exact .empty
  | flat t skip => cases h with | node y _ => exact .flat skip (stripped_head y t)
  | @deep A R P p l F G t off y ih =>
    cases h with
    | node m n =>
      obtain ⟨U,e⟩ := t.prefix
      rw [List.append_assoc] at e
      have r := ih (n P _ U e.symm (p,F) (by simp))
      have g : Tree.empty < G := Forest.empty_lt (y.nonempty (fun b => off (.inl b)))
      have k := public_send (A ++ P).length p l [] g r.ext
      exact .deep (y.keepsSkip off) (same_close ((Agree.refl _).snoc k.symm) r) (stripped_head m t)

end R5Z.History
