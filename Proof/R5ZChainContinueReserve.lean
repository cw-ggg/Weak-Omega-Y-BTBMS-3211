import R5ZChainContinueNative

/-! 每个普通正支自身就是 ε 极限，显式控制下一支的可选预留。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChain.HZY.Payment
open R5PointAnchor (child code)
open R5TriProbe (R)
open R5Global.Layers
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {n i j : ℕ}

theorem cap_limit (l : 0 < j) : Eps.Limit (R (child C j)) := by
  apply R5ZChain.RankBridge.limit_of_last _ (knownD.1.trans_le ((R5PointAnchor.increasing Cap.active).monotone l))
  rw [Eps.LastB,R5Global.Level.RawClean,← code,← Cap.prefixB,Cap.cols]
  cases j with
  | zero => omega
  | succ j =>
    simp [List.range_succ,Cap.pair]
    rw [← List.cons_append,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [show Cap.price (j+1) j ≠ .nil from by change TBMS.Native.Expr.snoc _ _ ≠ _;simp]

theorem reserve (h : rho (row n i) < R (child C j)) (l : 0 < j) : Reserve n i j := by
  have e := cap_limit l
  have p := Eps.Base.principal (.inr e.2.1)
  have f := p h e.1
  have u := (isNormal_opow one_lt_omega0).strictMono f
  rw [e.2.1] at u
  exact ⟨p (p u (by rw [← one_add_one_eq_two];exact p e.1 e.1)) e.1,by rw [Order.succ_eq_add_one];exact f⟩

theorem start : rho (row 0 0) ≤ R (child C 4) := by
  rw [Zero.row_zero];exact R5ZChainNested.bounds.1

theorem first : Reserve 0 0 5 := reserve (start.trans_lt (R5PointAnchor.increasing Cap.active (by decide))) (by decide)
end R5ZChainContinue
