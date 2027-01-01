import R5ZPhysBTPublic

/-! 改动末价前后之间的每张表，具有相同的列、槽前缀和末父。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

abbrev single (c : Column) := forest [c]

theorem level_interval {P R : Stack} {c d : Column} (lo : forest (P ++ [c]) ≤ forest R)
    (hi : forest R < forest (P ++ [d])) :
    ∃ a X, R = P ++ a::X ∧ single c ≤ single a ∧ single a < single d := by
  induction P generalizing R with
  | nil =>
    cases R with
    | nil => exact absurd (show forest [] < single c from rfl) lo.not_gt
    | cons a X =>
      refine ⟨a,X,rfl,le_of_not_gt (fun u => lo.not_gt (head_lt u _ _)),?_⟩
      exact lt_of_le_of_lt ((cons_le a [] X).mpr (empty_le_D3 _)) hi
  | cons c P ih =>
    cases R with
    | nil => exact absurd (show forest [] < forest ((c::P) ++ _) from rfl) lo.not_gt
    | cons a X =>
      rcases lt_trichotomy (single a) (single c) with u | u | u
      · exact absurd (head_lt u _ _) lo.not_gt
      · have eq : a = c := by simpa [single,forest] using u
        subst a
        obtain ⟨b,Y,rfl,h,l⟩ := ih ((cons_le _ _ _).mp lo) (lt_of_not_ge (fun e => hi.not_ge
          ((cons_le _ _ _).mpr e)))
        exact ⟨_,_,rfl,h,l⟩
      · exact absurd (head_lt u _ _) hi.not_gt

private theorem col_lt (a b : Column) : single a < single b ↔ Tree.cmpCol compare a b = .lt := by
  change Tree.cmpCols compare [a] [b] = .lt ↔ _
  rw [Tree.cmpCols,Tree.cmpCols]
  cases Tree.cmpCol compare a b <;> rfl

private theorem entry_lt {u v : ℕ × Forest} (h : single [u] < single [v]) (X Y : Column) :
    single (u::X) < single (v::Y) := by
  obtain ⟨p,H⟩ := u
  obtain ⟨q,G⟩ := v
  rw [col_lt,Tree.cmpCol,Tree.cmpCol] at h
  rw [col_lt,Tree.cmpCol]
  cases e : (compare p q).then (Tree.cmp compare H G) <;> simp_all only [Ordering.then,reduceCtorEq]

private theorem entry_le (u : ℕ × Forest) (X Y : Column) :
    single (u::X) ≤ single (u::Y) ↔ single X ≤ single Y := by
  rw [← not_lt,← not_lt,col_lt,col_lt]
  rw [show Tree.cmpCol compare (u::Y) (u::X) = _ from cmpCol_append_left_D3 [u] Y X]

private theorem slot_lt (p : ℕ) (X Y : Forest) : single [(p,X)] < single [(p,Y)] ↔ X < Y := by
  rw [col_lt,Tree.cmpCol,Tree.cmpCol,Forest.lt_iff_cmp,show compare p p = .eq from Std.ReflCmp.compare_self]
  cases Tree.cmp compare X Y <;> rfl

private theorem earlier_lt {p q : ℕ} (h : p < q) (X Y : Forest) : single [(p,X)] < single [(q,Y)] := by
  rw [col_lt,Tree.cmpCol,Nat.compare_eq_lt.mpr h]; rfl

theorem column_interval {l a : Column} {p : ℕ} {H G : Forest}
    (lo : single (l ++ [(p,H)]) ≤ single a) (hi : single a < single (l ++ [(p,G)])) :
    ∃ Y T, a = l ++ (p,Y)::T ∧ H ≤ Y ∧ Y < G := by
  induction l generalizing a with
  | nil =>
    cases a with
    | nil => exact absurd (show single [] < single [(p,H)] from rfl) lo.not_gt
    | cons v T =>
      obtain ⟨q,Y⟩ := v
      rcases lt_trichotomy q p with e | rfl | e
      · exact absurd (entry_lt (earlier_lt e _ _) _ _) lo.not_gt
      · refine ⟨Y,T,rfl,le_of_not_gt (fun u => lo.not_gt (entry_lt ((slot_lt _ _ _).mpr u) _ _)),?_⟩
        apply (slot_lt _ _ _).mp
        apply lt_of_le_of_lt _ hi
        apply (entry_le _ _ _).mpr
        cases T with
        | nil => exact le_rfl
        | cons a T => exact le_of_lt (by rfl)
      · exact absurd (entry_lt (earlier_lt e _ _) _ _) hi.not_gt
  | cons u l ih =>
    cases a with
    | nil => exact absurd (show single [] < single ((u::l) ++ _) from rfl) lo.not_gt
    | cons v T =>
      rcases lt_trichotomy (single [v]) (single [u]) with h | h | h
      · exact absurd (entry_lt h _ _) lo.not_gt
      · have eq : v = u := by simpa [single,forest] using h
        subst v
        obtain ⟨Y,S,rfl,a,b⟩ := ih ((entry_le _ _ _).mp lo)
          (lt_of_not_ge (fun e => hi.not_ge ((entry_le _ _ _).mpr e)))
        exact ⟨_,_,rfl,a,b⟩
      · exact absurd (entry_lt h _ _) hi.not_gt

end R5Z.PhysBT
