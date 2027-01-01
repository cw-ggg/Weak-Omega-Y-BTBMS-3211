import R5ZChainContinueTicket

/-! 两个接入口和无条件反例定位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChain.HZY.Payment
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {i j : ℕ}

theorem by_thin (h : ∀ i, rho (row 0 i) < R C → ∃ j, Thin i j) : rho (left 0) ≤ R C := by
  rw [left,← Blocks.cofinal _ _ (by decide)]
  apply Ordinal.iSup_le;intro i
  suffices e : rho (row 0 i) < R C from e.le
  induction i with
  | zero => rw [Zero.row_zero];exact R5ZChainNested.result
  | succ i ih =>
    obtain ⟨j,k⟩ := h i ih
    exact k.bound.trans_lt (R5PointAnchor.smaller Cap.active.ne _)

theorem fixed (h : ∀ i, ¬ Break i (5+i)) (i : ℕ) : rho (row 0 i) < R (child C (5+i)) := by
  induction i with
  | zero => exact (Order.lt_succ _).trans first.2
  | succ i ih => exact advance (h i) ((by decide : 2 ≤ 5).trans (Nat.le_add_right 5 i)) ih

theorem upper (h : ∀ i, ¬ Break i (5+i)) : rho (left 0) ≤ R C := by
  rw [left,← Blocks.cofinal _ _ (by decide)]
  exact Ordinal.iSup_le fun i => ((fixed h i).trans (R5PointAnchor.smaller Cap.active.ne _)).le

theorem locate (bad : R C < rho (left 0)) : ∃ i, rho (row 0 i) < R C ∧ R C ≤ rho (row 0 (i+1)) := by
  by_contra! no
  apply bad.not_ge
  rw [left,← Blocks.cofinal _ _ (by decide)];apply Ordinal.iSup_le;intro i
  suffices m : rho (row 0 i) < R C from m.le
  induction i with
  | zero => rw [Zero.row_zero];exact R5ZChainNested.result
  | succ i ih => exact no i ih

theorem obstruction (bad : R C < rho (left 0)) :
    ∃ i j, 2 ≤ j ∧ rho (row 0 i) < R C ∧ R C ≤ rho (row 0 (i+1)) ∧
      ∀ m ≥ j, Reserve 0 i m ∧ Break i m ∧
        ∃ l, ∀ k ≥ l, ∀ z : Cut, R z < R (child C (m+4)) → Receipt 0 i m k z →
          R z < rho (floorPoint i k) := by
  obtain ⟨i,f,b⟩ := locate bad
  obtain ⟨j,q⟩ := Cap.room f
  refine ⟨i,j+2,by omega,f,b,?_⟩
  intro m l
  have h := q.trans_le ((R5PointAnchor.increasing Cap.active).monotone (by omega : j ≤ m))
  refine ⟨reserve h (by omega),?_,?_⟩
  · by_contra e
    exact b.not_gt ((advance e (by omega) h).trans (R5PointAnchor.smaller Cap.active.ne _))
  have r : ¬ Thin i m := fun v => b.not_gt (v.bound.trans_lt (R5PointAnchor.smaller Cap.active.ne _))
  unfold Thin at r;push Not at r
  obtain ⟨u,v⟩ := r
  exact ⟨u,fun k g z p a => v k g z p a⟩
end R5ZChainContinue
