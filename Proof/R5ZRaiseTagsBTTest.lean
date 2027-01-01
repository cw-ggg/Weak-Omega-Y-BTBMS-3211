import R5ZRaiseTagsBT
import R5ZRaiseDescBTTest

set_option maxHeartbeats 3000000
namespace R5ZRaiseTagsBT.Examples
open BTBMS R5ZFan R5ZZoneBTRun R5ZRaisedBT R5ZTreeBT R5ZHeadWF
open R5ZRaisedBT.Test (target innerKid)
open R5ZRaiseDescBT.Example (spare)
open R5Z.Cantor (Codec Named B)

theorem minimal : supportLeaves R5ZRaisedBT.Test.first = [] ∧
    (book R5ZRaisedBT.Test.first).old = [] ∧ (book R5ZRaisedBT.Test.first).high = [] ∧
    Codec.forests.changeSmall Codec.words Tree.empty = some [] := by decide +kernel

theorem nested : (book innerKid).high = [R5ZRaisedBT.Test.first] ∧
    supportLeaves innerKid = [] ∧ supportLeaves target = [Codec.forests.tag 0] := by decide +kernel

theorem hole : (book spare).old = [Codec.forests.tag 1] ∧
    Codec.forests.moveSmall Codec.words (Codec.forests.tag 1) = some (Codec.words.tag 1) ∧
    supportLeaves target = [Codec.forests.tag 0] := by decide +kernel
end R5ZRaiseTagsBT.Examples
