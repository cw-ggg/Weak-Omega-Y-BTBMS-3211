import R5ZYZoneCut
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- The composition argument of `Thin.combine_return` with an arbitrary initial root. -/
theorem split_return (v : A.Over r (d+L) j) (k : 0 < d) (l : 0 < L)
    (g : ∀ i, ¬A.Over r d i) (h : Failure.Local A (r+d)) (q : A.Slide A (r+d) L (r+d+1)) : False := by
  have prop : ∀ i, r ≤ i → i < j → A.Slide A (r+d) L (i+d+1) := by
    intro i m
    induction i,m using Nat.le_induction with
    | base => exact fun _ => q
    | succ i m ih =>
      intro t
      exact (Failure.factor_step (Nat.le_add_right r d) le_rfl (by omega : r < i+1)
        (v.prior.restrict t) (.refl _ _) (Agree.refl _ _).dom
        (by rw [Nat.succ_add i];exact ih (by omega)) k l (g _) (h le_rfl)).1
  have y := v.start
  have a : A.Slide A (r+d) L (j+d) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_add i];exact prop i (by omega) (by omega)
  obtain ⟨B,p,m,b⟩ := v.failed
  rw [← Nat.add_assoc] at m b
  exact b.2 ((Failure.factor_step (Nat.le_add_right r d) le_rfl y p m b.1 a k l (g _) (h le_rfl)).2.match_col
    (Nat.lt_succ_self _) _)

theorem across_second (h : Strong t) (l : 1 < r) (y : (code t).Over r d i)
    (k : r < j) (v : j < r+d) (b : j < len t) (a : t.val[j] = 4) :
    (code t) second 1 (r+d) := by
  have f : (code t).Free 2 (j-2) := by
    apply four_free h _ (by rwa [Nat.add_sub_of_le (by omega : 2 ≤ j)])
    simpa only [Nat.add_sub_of_le (by omega : 2 ≤ j)] using a
  rw [Table.Free,Nat.add_sub_of_le (by omega : 2 ≤ j)] at f
  have q := R5Z.Thin.over_return y
  obtain ⟨g,x,z,u,w⟩ := h.upper l (by rw [code_n];omega)
  rcases u.eq_or_lt with rfl|u
  · exact (q l).mp (lower z (Loc.head _ _ _) (above_min h.toThin z (w.resolve_left (lt_irrefl _))))
  exact (f u ((lt z).trans k) v.le ((q (lt z)).mp z)).elim

end R5ZYZone
