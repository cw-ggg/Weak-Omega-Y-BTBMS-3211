import R5ZLiftRenameBT
import R5ZRaiseTagsBTTest

/-! 旧名有空档及附高中的双裸孩子能得到同一个稳定单字。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZLiftRenameBT.Test
open BTBMS R5ZZoneBTRun R5ZRaisedBT
open R5ZRaisedBT.Test (innerKid target)
open R5ZRaiseDescBT.Example (spare)
open R5ZTreeBT (book)
open R5Z.Cantor (B Codec)
open R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (bFace)

example : bRun.RenameRaised bFace B := renameRaised

example {x : Forest} {b : BBook} {w : List Forest} (u : RealHead x) (g : bRun.raise x = some (b,w)) :
    bRun.stable x = true ↔ b.high = [] ∧ ∃ d, w = [d] ∧ RealHead d ∧ bRun.stable d = true :=
  stable_raise_iff u g

theorem gap : rename (Codec.forests.low [Codec.forests.tag 1]) spare = some target ∧
    bRun.raise spare = some (book spare,[target]) ∧ bRun.raise target = some (book target,[target]) ∧
    (book spare).old ≠ (book target).old ∧ bRun.stable spare = bRun.stable target := by
  refine ⟨by decide +kernel,?_,?_,by decide +kernel,by decide +kernel⟩
  · change upB spare = _;rw [upB,show word spare = some [target] by decide +kernel];rfl
  change upB target = _;rw [upB,show word target = some [target] by decide +kernel];rfl

theorem high_slots : bRun.raise innerKid = some (book innerKid,[target]) ∧
    bRun.stable target = true ∧ (book innerKid).high ≠ [] ∧ bRun.stable innerKid = false := by
  refine ⟨?_,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  change upB innerKid = _;rw [upB,show word innerKid = some [target] by decide +kernel];rfl
end R5ZLiftRenameBT.Test
