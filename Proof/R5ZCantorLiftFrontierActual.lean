import R5ZCantorLiftDeepPrior
/-! Full input checks can distinguish a settled gap of either restricted port
from a pending call. No assertion about a different reader follows. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Decide
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Machine)
open R5ZEvenBody (table)
open R5ZStableScanY (sample)
open R5ZSelfTerm (YMachine BMachine)
open R5Z.Cantor.Queries.LiftRun.Even (weakMachine ordinaryMachine)
open Weak (Word)
open BTBMS (Forest)

theorem self_fail (n : ℕ) (y : Forest) : failure YMachine BMachine (n+1) sample y = true := by
  have v : yRun.Level yFace 0 sample := level_zero.mpr ⟨(Even.all 1).native.fin,(Even.all 1).native.stable⟩
  have t := (badOne_iff yRun bRun weakTest ordinaryTest Codec.words_ok YMachine (n+1) sample).mpr
    ⟨v,.inl (Example.example_even.2 n)⟩
  simp only [failure,alarm,t,Bool.true_or]

theorem even_gap (k n : ℕ) :
    probe bRun yRun ordinaryMachine n (R5ZEvenBody.head k) = some none := by
  have u := (Deep.target k).stable
  refine (probe_no u).mpr ⟨?_,R5ZSelfTerm.unread u (Deep.earlier k)⟩
  have v : ordinaryMachine.read (R5ZEvenBody.head k) = none := Deep.earlier k
  simp [ready,R5ZTipDepth.inner,v]

theorem even_fail (k n : ℕ) (x : Word) : failure weakMachine ordinaryMachine n x (R5ZEvenBody.head k) = true := by
  have v : bRun.Level bFace 0 (R5ZEvenBody.head k) :=
    level_zero.mpr ⟨R5ZEvenBody.ready k,(Deep.target k).stable⟩
  have t := (badOne_iff bRun yRun ordinaryTest weakTest Codec.forests_ok ordinaryMachine n _).mpr
    ⟨v,.inl (even_gap k n)⟩
  simp only [failure,alarm,t,Bool.or_true,Bool.true_or]

theorem even_descent : Starts weakMachine ordinaryMachine := ⟨R5ZEvenTerm.initialY,R5ZEvenTerm.initialB⟩

theorem gaps : ¬ Tests YMachine BMachine ∧ ¬ Tests weakMachine ordinaryMachine :=
  ⟨hit _ _ (self_fail 0 .empty),hit _ _ (even_fail 0 0 [])⟩
end R5Z.Cantor.Queries.LiftRun.Frontier.Decide
