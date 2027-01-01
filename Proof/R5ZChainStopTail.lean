import R5ZChainStopForced

/-! 固定弱支。最终失败与否是可反用的端点判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T : Table} {p n i j : ℕ} {q : T.Peak p (bare 4 1) 4} {y t : Cut} {α β : Ordinal.{0}}

theorem row_bound (v : Failure i j q y n t) : R (child C j) < rho (row 0 (i+1)) := by
  have l := (floor v).trans_lt (v.deficit.trans (lt_wt (term_step q v.last le_rfl _)))
  exact l.trans_le ((monotone (path_four v.atRow) le_rfl).trans_eq (Segment.cut 0 _).2.1)

theorem tail : R C < rho (left 0) ↔ ∃ i J, ∀ j ≥ J, Break i j := by
  constructor
  · intro b
    obtain ⟨i,j,_,_,_,h⟩ := obstruction b
    exact ⟨_,_,fun m k => (h m k).2.1⟩
  rintro ⟨i,J,h⟩
  suffices l : R C ≤ rho (row 0 (i+1)) from l.trans_lt (R5ZChainBill.row_lt _)
  by_contra! e
  obtain ⟨j,m⟩ := Cap.room e
  obtain ⟨_,_,_,_,_,_,v⟩ := h (j+J) (by omega)
  exact (m.trans_le ((R5PointAnchor.increasing Cap.active).monotone (Nat.le_add_right j J))).asymm (row_bound v)

theorem rows : rho (left 0) ≤ R C ↔ ∀ i, ∃ J, ∀ j ≥ J, ¬ Break i j := by
  constructor
  · intro b i
    obtain ⟨J,m⟩ := Cap.room ((R5ZChainBill.row_lt (i+1)).trans_le b)
    refine ⟨J,?_⟩
    rintro _ k ⟨_,_,_,_,_,_,v⟩
    exact (m.trans_le ((R5PointAnchor.increasing Cap.active).monotone k)).asymm (row_bound v)
  intro h;rw [← not_lt,tail];rintro ⟨i,j,u⟩
  obtain ⟨k,f⟩ := h i;exact f (j+k) (by omega) (u _ (by omega))

theorem below_hit (h : convert α = R C) (v : Failure i j q y n t) :
    R y < α ∧ wt 4 T ≤ R C ∧ wt 4 (term q (n+1)) < R C := by
  have a := strict.lt_iff_lt.mp (((ticket_gap v).1.trans (ceiling v)).trans_eq h.symm)
  have m := (coordinates v).2.2.symm.trans_le ((strict.monotone (Order.succ_le_iff.mpr a)).trans_eq h)
  exact ⟨a,m,(lt_wt (term_step q v.last le_rfl _)).trans_le m⟩

theorem at_limit (h : convert α = R C) (u : Order.IsSuccLimit α) (k : β < α) :
    ∃ J, ∀ ⦃j⦄, J ≤ j → ∀ ⦃i T p⦄ ⦃q : Table.Peak T p (bare 4 1) 4⦄ ⦃y n t⦄,
      Failure i j q y n t → β < R y ∧ R y < α := by
  obtain ⟨J,m⟩ := Cap.room ((strict (u.succ_lt k)).trans_eq h)
  refine ⟨J,?_⟩
  intro j e i T p q y n t v
  have a := (m.trans_le ((R5PointAnchor.increasing Cap.active).monotone e)).trans_le (floor v)
  refine ⟨lt_of_not_ge (fun l => ?_),(below_hit h v).1⟩
  exact (a.trans ((ticket_gap v).2.1.trans (ticket_gap v).2.2)).not_ge (strict.monotone (Order.succ_le_succ l))
end R5ZChainStop
