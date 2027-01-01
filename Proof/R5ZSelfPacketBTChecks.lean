import R5ZSelfPacketBT
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfPacketBT
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableScanY (plain one charged grade)
open R5ZFullTowerPacket (unpack pack push StackRun stack_eval)
open R5ZStableCrownBT (Pad Prune)
open R5ZFullReadY (delta vacuum)
open R5ZFullTowerPacket (single)

/-- 根有两个同胞。首棵先高后低，第三列只补一裸，第四列本来就有两裸。 -/
def mixed : Forest := forest [[],[(0,D 1)],[(1,D 2)],[(1,Tree.empty),(0,I 3)],
  [(0,Tree.empty),(0,Tree.empty),(0,Tree.empty)]]

def mixedTrees : List BTree :=
  let a : BTree := .mk (.odd 1 [(1,delta)] []) vacuum
  let b : BTree := .mk (.odd 0 [(0,single)] []) vacuum
  [.mk (.odd 0 [(0,delta)] [a]) (.mk [b] Tree.empty),.mk (.odd 0 [(0,vacuum)] []) vacuum]

theorem mixed_read : readBT mixed = some mixedTrees := rfl
theorem mixed_write : writeBT 4 mixedTrees = some mixed := rfl

theorem insufficient {m : ℕ} (h : m < 4) : writeBT m trees = none := by
  cases e : writeBT m trees with
  | none => rfl
  | some J => exact (h.not_ge ((actual.2.2.2 m J).mp e).2).elim

/-- 任意未经读图约束的包可能只写出两裸。此类入口没有 S 头逆读。 -/
theorem raw_boundary :
    writeBT 1 [.mk (.odd 0 [] []) vacuum] = some (forest [[],bar 0 2]) ∧
    readBT (forest [[],bar 0 2]) = none := ⟨rfl,rfl⟩

#guard (readBT table).isSome
#guard writeBT 4 trees == some table
#guard writeBT 12 trees == some table
#guard (writeBT 3 trees).isNone
#guard ((readBT mixed).bind (writeBT 4)) == some mixed
#guard ((readBT mixed).bind (writeBT 3)).isNone
#guard (readBT (forest [[(0,D 1)]])).isNone
#guard (readBT (forest [[],[(0,D 2)]])).isNone
#guard (readBT (forest [[],[(0,I 1),(0,D 1)]])).isNone
#guard (readBT (forest [[],[(0,D 1)],[(1,Tree.empty),(2,I 2)]])).isNone
#guard (writeBT 5 [.mk (.odd 1 [(0,single)] []) vacuum]).isNone
#guard (writeBT 5 [.mk (.odd 0 [(1,single)] []) vacuum]).isNone
#guard (writeBT 5 [.mk (.odd 0 [(0,single)] []) single]).isNone
#guard (readBT (R5ZFullBTPair.table 3 true)).isSome
#guard ((readBT (R5ZFullBTPair.table 3 false)).bind (writeBT 2)) == some (R5ZFullBTPair.table 3 false)

end R5ZSelfPacketBT
