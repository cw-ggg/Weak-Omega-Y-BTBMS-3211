import R5ZFeeActiveRank
/-! 联合入口。原词不限后缀时，单列实付和两份试写均不需要整词的私片许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {j q d n : ℕ} {g : Addr}
open OmegaY.Expansion.Dynamics (Expr)
variable {word u₀ v₀ : Expr}

def Result (word : Expr) (q d j : ℕ) (g : Addr) :=
  (DueOld (code word) q (q+d) → Route (fees original (code word)) (code word) q (q+d)) ∧
  (∀ stop, RankedHigh (fees original (code word)) (code word) stop q d) ∧
  ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n ∧ Early (code u) (code v) q d ∧ TrialResult u v q d g

variable (f : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
include f top fee head use

theorem actual_fees : Result word q d j g := by
  obtain ⟨u,v,n,t,k⟩ := actual_trial_result f top fee head use
  exact ⟨actual_route (code_order _) (relative head) f top.bit _,
    actual_rank (code_order _) (relative head) f use top.bit fee _,u,v,n,t,trial_early f fee head t,k⟩

theorem actual_with_forest (c : CheckAt (code word) (Pending q d j)) (e : Inactive (code word)) :
    Actual (code word) original ∧ Result word q d j g := by
  have z := c.done (fun ⦃_ _ _⦄ t => pending_over f t)
  obtain ⟨a,_,_⟩ := anchored q d ((relative head).at_public (code_order _) top.bit fee).2
  exact ⟨actual a (code_order _) (relative head) z e,actual_fees f top fee head use⟩

theorem actual_bounded (w : (code word).n ≤ j+d+2) :
    Actual (code word) original ∧ BodyReview (code word) q d j (original.fill (code word)) ∧
    PriceSource (code word) (quoteBody (code word) (original.fill (code word))) ∧ Result word q d j g := by
  obtain ⟨z,e,k⟩ := empty_checks (code_order _) (relative head) f w
  have p := ((relative head).at_public (code_order _) top.bit fee).2
  obtain ⟨a,_,_⟩ := anchored q d p
  obtain ⟨c,y,t⟩ := actual_review a (code_order _) (relative head) z e p k
  exact ⟨c,y,t,actual_fees f top fee head use⟩
end
end R5Z.Fee.Pieces.Forest.Active
