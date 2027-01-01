import R5ZStableLineBTBridge
set_option autoImplicit false
namespace R5ZStableLineBT
open BTBMS (Forest)
open R5ZStableScanY (plain one)
open R5ZStableBT (encodeHead)
open R5TriProbe (L)

/-- 原名资格测试通过，且两条路径在 k = 0 已分开。 -/
theorem ready (k : ℕ) : R5ZRaisedBT.isHead (head k) = true ∧
    (read (head k)).bind write = some (head k) ∧
    (write (trees k)).bind read = some (trees k) ∧ trees k ≠ bareTrees := by
  rw [read_head,write_trees,Option.bind_some,Option.bind_some,read_head,write_trees]
  exact ⟨R5ZRaisedBT.head_iff.mpr (real k),rfl,rfl,(separate k).1.symm⟩

#guard headIndex (encodeHead (L 0)) == some 0
#guard headIndex (encodeHead (L 1)) == some 1
#guard (read (head 2)).bind treeIndex == some 2
#guard (read (head 2048)).bind treeIndex == some 2048
#guard (write (trees 2048)).bind headIndex == some 2048
#guard (read (L 1)).isNone
#guard (read R5ZStableInflate.Pure.name).isNone
#guard (write bareTrees).isNone
#guard (write []).isNone
#guard (write [.mk (.odd 0 [(0,.mk [.mk .dual (.mk [] one)] one)] []) (.mk [] .empty)]).isNone
#guard (write [.mk (.odd 0 [(0,.mk [plain .empty] one)] []) (.mk [] .empty)]) == some (head 1)

end R5ZStableLineBT
