import R5ZChainStopFamily

/-! 任意一族最终失败票据，连同首个达到 C 的份数在内，各项参数唯一。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
variable {T V : Table} {p n i j m k d e : ℕ} {q : T.Peak p (bare 4 1) 4}
  {w : V.Peak d (bare 4 1) 4} {y x t : Cut}

theorem Family.gap (b : Family i j q y n) : convert (R y) < R C ∧ R C < convert (Order.succ (R y)) := by
  obtain ⟨_,v⟩ := b j le_rfl
  obtain ⟨l,_,h⟩ := ticket_gap v
  exact ⟨l.trans (v.budget.trans (R5PointAnchor.smaller Cap.active.ne _)),b.window.2.trans_lt h⟩

theorem uniform_iff : Uniform ↔ ∃ i j T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ y n, Family i j q y n := by
  constructor
  · rintro ⟨i,T,p,q,y,n,j,_,b⟩
    exact ⟨i,j,T,p,q,y,n,fun _ k => (b _ k).2⟩
  rintro ⟨_,_,_,_,_,_,_,b⟩;exact gap_iff.mpr ⟨_,b.gap⟩

theorem index_lt (a : i < k) (u : Failure i j q y n t) {s : Cut} (v : Failure k e w x m s) :
    R y < R x := by
  have h : Reach 5 (Blocks.B 0 (i+1)) (Blocks.B 0 k) := weaken (branch_path 0 a) (by decide)
  exact u.prior.trans_le ((lower_exact i).symm.trans_le ((monotone h le_rfl).trans v.fromRow))

theorem Family.unique (b : Family i j q y n) (c : Family k e w x m) :
    y = x ∧ i = k ∧ T = V ∧ p = d ∧ n = m := by
  have t : R y = R x := le_antisymm
    (Order.lt_succ_iff.mp (strict.lt_iff_lt.mp (b.gap.1.trans c.gap.2)))
    (Order.lt_succ_iff.mp (strict.lt_iff_lt.mp (c.gap.1.trans b.gap.2)))
  obtain ⟨_,u⟩ := b j le_rfl
  obtain ⟨_,v⟩ := c e le_rfl
  have a : i = k := le_antisymm (le_of_not_gt (fun h => t.symm.not_lt (index_lt h v u)))
    (le_of_not_gt (fun h => t.not_lt (index_lt h u v)))
  obtain rfl := (same_parent u v).mpr t
  obtain rfl := Nat.succ.inj (u.last.symm.trans v.last)
  refine ⟨Height.ordinal_eq t,a,rfl,rfl,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun h => b.window.1.not_ge (c.window.2.trans (monotone (earlier q le_rfl h) le_rfl))
  exact le_of_not_gt fun h => c.window.1.not_ge (b.window.2.trans (monotone (earlier q le_rfl h) le_rfl))
end R5ZChainStop
