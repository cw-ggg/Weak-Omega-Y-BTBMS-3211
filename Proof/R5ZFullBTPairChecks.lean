import R5ZFullBTPairRun
import R5ZStableLineBTChecks
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFullBTPair
open R5ZStableScanY (one)

theorem distinct (k : ℕ) : head k false ≠ head k true ∧ trees k false ≠ trees k true := by
  constructor
  · intro h
    have t := congrArg R5ZStableBT.decodeHead h
    rw [decoded,decoded] at t
    have a := raw_iff.mpr t
    rw [raw_iff.mpr (rfl : original k false = original k false)] at a
    simp at a
  intro h
  have a := tree_iff.mpr h
  rw [tree_iff.mpr (rfl : trees k false = trees k false)] at a
  simp at a

#guard (read (head 0 false)).bind treeIndex == some (0,false)
#guard (read (head 0 true)).bind treeIndex == some (0,true)
#guard (read (head 2048 true)).bind treeIndex == some (2048,true)
#guard (write (trees 2048 false)) == some (head 2048 false)
#guard (write (trees 1 true)).bind read |>.isSome
#guard (read (original 0 true)).isNone
#guard (read (R5ZStableLineBT.head 0)).isNone
#guard (write []).isNone
#guard (write [root (paid 0) (paid 0) one]).isNone
#guard (write [root (paid 1) (paid 2) one]).isNone
#guard (write [root (paid 1) (.mk [.mk .dual (.mk [] one)] .empty) one]).isNone
#guard (write [root (paid 1) (paid 1) (.node [[],[]])]).isNone
#guard forward [4,9,23] == some (head 0 false)
#guard forward [4,9,24] == some (head 0 true)
#guard backward (head 0 false) == some [4,9,23]
#guard backward (head 0 true) == some [4,9,24]
#guard toOrdinary [1,3,9] == some (original 0 false)
#guard toOrdinary [1,3,10] == some (original 0 true)
#guard toWeak (original 0 false) == some [1,3,9]
#guard toWeak (original 0 true) == some [1,3,10]
end R5ZFullBTPair
