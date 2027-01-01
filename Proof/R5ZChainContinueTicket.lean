import R5ZChainContinueThin

/-! 一旦第 4 列的新增份没有缺口，原正支票据的每个选择都足够支付。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChain.HZY.Payment
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {i j k a : ℕ} {z t : Cut} {s : List ℕ} {b : TBMS.Native.Expr}

theorem ticket (v : ¬ Break i j) (l : 2 ≤ j) (r : Reserve 0 i j)
    (p : Zero.Ticket (terminal 0 i k) j a s b t) (m : ℕ) :
    wt 4 (board (OmegaY.PTO.child (terminal 0 i k) m)) < R (child t m) := by
  have q := advance v l ((Order.lt_succ _).trans r.2)
  rw [(all_children i k m).1]
  have g := (R5PointAnchor.increasing Cap.active).monotone (show j+1 ≤ j+3 by omega)
  exact ((OmegaY.PTO.child_lt _ (nonempty _ (by rw [p.source.1];exact Nat.lt_succ_self _)) _).trans
    (between _ _ _).2).trans (q.trans_le (g.trans (p.permit.reply m).2.2.1))

theorem acquire (v : ¬ Break i j) (l : 2 ≤ j) (r : Reserve 0 i j) : Thin i j := by
  intro k
  obtain ⟨a,s,b,t,z,p,e,d,u,_⟩ := Zero.positive r.2 k
  refine ⟨k,le_rfl,z,d,u,?_⟩
  rw [floorPoint,← (all_children i k 0).1]
  exact ((ticket v l r p 0).trans ((p.permit.reply 0).2.2.2.trans e)).le

theorem first_bill : ∃ x z, Bill 5 (Blocks.B 0 1) x z ∧ R z < R (child C 6) :=
  open_bill (by decide) ((Order.lt_succ _).trans first.2)

theorem first_ticket (k : ℕ) : ∃ a s b t z, Zero.Ticket (terminal 0 0 k) 5 a s b t ∧
    R t < R z ∧ R z < R (child C 9) ∧ Receipt 0 0 5 k z ∧
    ((∀ m, wt 4 (board (OmegaY.PTO.child (terminal 0 0 k) m)) < R (child t m)) ∨ Break 0 5) := by
  obtain ⟨a,s,b,t,z,p,e,d,u,_⟩ := Zero.positive first.2 k
  refine ⟨a,s,b,t,z,p,e,d,u,?_⟩
  by_cases v : Break 0 5
  · exact .inr v
  exact .inl (ticket v (by decide) first p)
end R5ZChainContinue
