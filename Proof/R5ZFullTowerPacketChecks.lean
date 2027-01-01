import R5ZFullTowerPacket
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

/-- 第二个非空列有两笔独立双裸，每笔各一列。 -/
theorem second (k : ℕ) : (table (k+1)).cols[2]? = some [pair 1,pair 1] := rfl

theorem insufficient {k f : ℕ} (h : f < k+2) : writeBT f (forestB (k+2)) = none := by
  unfold writeBT;rw [if_neg]
  intro z
  obtain ⟨m,b,e⟩ := width_root.mp z
  have u := (write_packet (J:=table m) k).mp (by rw [e];exact raw_write m)
  have v := congrArg (fun j => j.cols.tail.length) u
  change (rows 0 (m+1)).length = (rows 0 (k+1)).length at v
  rw [rows_length,rows_length] at v;omega

#guard (readBT (table 0)).isSome
#guard (readBT (table 1)).isSome
#guard (readBT (table 9)).isSome
#guard ((scanTable (table 6)).bind (emitTable 8)) == some (table 6)
#guard ((readBT (table 12)).bind (writeBT 14)) == some (table 12)
#guard writeBT 2 (forestB 2) == some (table 0)
#guard writeBT 16 (forestB 9) == some (table 7)
#guard (writeBT 6 (forestB 7)).isNone
#guard (writeBT 8 (forestB 1)).isNone
#guard (writeBT 8 []).isNone
#guard (readBT (R5ZFullPairRank.target 3 true)).isNone
#guard (readBT (.node [[pair 0],cap 0,row 1 0 true])).isNone
#guard (readBT (.node [[],cap 0,cap 1,row 1 1 true])).isNone
#guard (readBT (.node [[],cap 0,row 1 0 false])).isNone
#guard (writeBT 8 [.mk (.odd 0 [(0,delta)] [.mk (.odd 1 [(1,delta),(0,single)] []) vacuum]) vacuum]).isNone

end R5ZFullTowerPacket
