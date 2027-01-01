import R5ZChainStopUnique

/-! 一旦 C 落入一个开跳区间，任何足够晚的单条失败也只能在同一份发生。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
variable {T V : Table} {p n i j m k d e : ℕ} {q : T.Peak p (bare 4 1) 4}
  {w : V.Peak d (bare 4 1) 4} {y x t s : Cut} {α : Ordinal.{0}}

theorem floor (v : Failure k e w x m s) : R (child C e) ≤ R s := lower (v.word.trans (expose _ _ _ _))

theorem ceiling (v : Failure k e w x m s) : R s < R C := v.budget.trans (R5PointAnchor.smaller Cap.active.ne _)

theorem Family.forced (b : Family i j q y n) (v : Failure k e w x m s)
    (l : wt 4 (term q n) < R (child C e)) :
    x = y ∧ k = i ∧ V = T ∧ d = p ∧ m = n ∧ Failure i e q y n s := by
  obtain ⟨_,u⟩ := b j le_rfl
  have z : convert (R y) ≤ wt 4 (term q n) := by
    rw [(coordinates u).1];exact monotone (earlier q le_rfl (Nat.zero_le _)) le_rfl
  have a := l.trans_le (floor v)
  obtain ⟨r,h,t⟩ := ticket_gap v
  have f := ceiling v
  have g : R x = R y := le_antisymm
    (Order.lt_succ_iff.mp (strict.lt_iff_lt.mp ((r.trans f).trans b.gap.2)))
    (Order.lt_succ_iff.mp (strict.lt_iff_lt.mp (z.trans_lt (a.trans (h.trans t)))))
  have c : k = i := le_antisymm (le_of_not_gt (fun h => g.symm.not_lt (index_lt h u v)))
    (le_of_not_gt (fun h => g.not_lt (index_lt h v u)))
  obtain rfl := (same_parent v u).mpr g
  obtain rfl := Nat.succ.inj (v.last.symm.trans u.last)
  have eq : m = n := le_antisymm (le_of_not_gt (fun h => f.not_ge
    (b.window.2.trans ((monotone (earlier q le_rfl h) le_rfl).trans (prior_paid v).le))))
    (le_of_not_gt (fun t => a.not_ge (h.le.trans (monotone (earlier q le_rfl t) le_rfl))))
  obtain rfl := Height.ordinal_eq g
  subst k m
  exact ⟨rfl,rfl,rfl,rfl,rfl,v⟩

theorem Family.eventually (b : Family i j q y n) :
    ∃ J, ∀ e ≥ J, ∃ t, Failure i e q y n t ∧
      ∀ ⦃k V d⦄ ⦃w : Table.Peak V d (bare 4 1) 4⦄ ⦃x m s⦄, Failure k e w x m s →
        x = y ∧ k = i ∧ V = T ∧ d = p ∧ m = n ∧ s = t := by
  obtain ⟨J,l⟩ := Cap.room b.window.1
  refine ⟨j+J,?_⟩
  intro e u
  obtain ⟨t,h⟩ := b e (by omega)
  refine ⟨t,h,?_⟩
  intro k V d w x m s v
  obtain ⟨a,c,f,g,d',v'⟩ := b.forced v (l.trans_le ((R5PointAnchor.increasing Cap.active).monotone (by omega : J ≤ e)))
  exact ⟨a,c,f,g,d',R5PointAnchor.code_inj (v'.word.trans h.word.symm)⟩
end R5ZChainStop
