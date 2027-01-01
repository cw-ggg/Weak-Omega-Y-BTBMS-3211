import R5ZRenameYGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRenameY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun
variable {A B C : Table} {r i x m n b j e d k : ℕ}

/-- 原表 B 与新表 C 分别删去区首之后的数字，得到共同的 A。 -/
theorem transfer (p : Ins A B (e+1) b) (q : Ins A C (e+1) n)
    (o : B.Ordered) (safe : Failure.Local B 2) (l : 2 ≤ e)
    (early : ∀ j, 2 ≤ j → j < e → ¬ Low C j)
    (weak : ∀ j, e ≤ j → j < e+1+n → ∀ ⦃g a⦄, a < e → C g a j → g = G)
    (late : ∀ j, e+1+n ≤ j → j < C.n → C second 1 j)
    (body : ∀ ⦃r d i⦄, e ≤ r → r < e+1+n → ¬ C.Over r d i) : Failure.Local C 2 := by
  intro r d i hr y
  have h := y.start
  have g := y.width
  have u := y.bound_end
  rcases lt_or_ge r e with a|a
  case inr =>
    rcases lt_or_ge r (e+1+n) with f|f
    · exact body a f y
    have v : Failure.Local A (e+1) := ins_local p o (fun ⦃_ _ _⦄ h => safe (by omega))
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : n ≤ r)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : n ≤ i)
    exact v (by omega : e+1 ≤ s) (Failure.reflect_over (q.restricts _) (by omega) y)
  rcases lt_or_ge (r+d) e with f|f
  · rcases le_or_gt (i+d) e with t|t
    · exact safe hr (y.change ((p.same.trans q.same.symm).restrict (by omega)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ e)
    apply early j (by omega) (by omega)
    intro g k v
    have z := y.prior.carry (by omega : j < i) v
    rw [push_right (by omega : r ≤ j)] at z
    exact (minG v).antisymm' ((Failure.raised _ _ _).trans_eq (weak _ le_rfl (by omega) (lt z) z))
  rcases lt_or_ge (r+d) (e+1+n) with t|t
  · apply early _ hr a
    intro g k v
    exact weak _ f t ((lt v).trans a) ((R5Z.Thin.over_return y (lt v)).mp v)
  have lim : i < e+1 := by
    by_contra! k
    have z := (y.prior.late k a.le hr).mp (late (e+d) (by omega) (by omega))
    have m := weak e le_rfl (by omega) (by omega : 1 < e) z
    exact (by decide : second ≠ G) m
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : n ≤ d)
  exact safe hr (grow_gap p (by omega) lim (reduce_gap q (by omega) lim y))

variable {s t v : Expr} {pre l w z : Word} {g : Zones}

theorem after (h : Strong t) (a : Legal false ([1,2] ++ pre) g) (f : values g = [])
    (eq : t.val = ([1,2] ++ pre) ++ render g) (z : 4 ∈ pre) (q : Above 4 (render g))
    (c : Clear t ([1,2] ++ pre).length) :
    ∀ j, ([1,2] ++ pre).length ≤ j → j < (code t).n → (code t) second 1 j := by
  induction g generalizing pre with
  | nil => intro j a b;rw [code_n,len,eq,show render [] = [] from rfl,List.append_nil] at b;exact (a.not_gt b).elim
  | cons i g ih =>
    cases a with
    | hole => contradiction
    | @keep _ _ x m o k r =>
      rw [render_keep] at eq
      have o₀ := full_owner z (q _ List.mem_cons_self) o
      have u := skipped o₀ eq (by decide) (show m+1 < x from k).ne'
      have l : 1 < ([1,2] ++ pre).length := by simp
      intro j a b
      rcases a.eq_or_lt with e|e
      · exact e ▸ clear_high h c l u
      apply ih (pre:=pre ++ [x]) r f (by simpa using eq) (List.mem_append_left _ z)
        (fun _ y => q _ (.tail _ y)) _ j _ b
      · rw [←List.append_assoc,List.length_append,List.length_singleton];exact skip_clear h c l u
      rw [←List.append_assoc,List.length_append,List.length_singleton];exact e

theorem clear_of_high (h : Strong t) (l : 2 ≤ e)
    (high : ∀ i, 2 ≤ i → i < e → ¬ Low (code t) i) : Clear t e := by
  induction e,l using Nat.le_induction with
  | base => intro i x a b;omega
  | succ e l ih => exact skip_clear h (ih (fun _ a b => high _ a (by omega))) l (high _ l (by omega))

theorem suffix_clear (h : Clear t pre.length) (eq : t.val = (pre ++ (m+1)::l) ++ w)
    (a : Above m l) (q : R5ZZoneYRun.Stop m w) : Clear t (pre.length+1+l.length) := by
  rw [List.append_assoc,List.cons_append] at eq
  have y := clear_body h eq rfl
  rwa [(R5ZZoneYRun.cut a q).1] at y

end R5ZRenameY
