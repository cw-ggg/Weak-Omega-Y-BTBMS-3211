import R5ZFullTowerPacketGraph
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

variable {ts : List BTree} {J : Forest} {fuel k : ℕ}

theorem read_range : ReadBT J ts ↔ ∃ k, J = table k ∧ ts = forestB (k+2) := by
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨t,rfl,a⟩ := r
    obtain ⟨k,rfl⟩ := (lines_root t).mp l
    exact ⟨k,rfl,(read_packet k).mp ⟨_,rfl,a⟩⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨(lines_root _).mpr ⟨k,rfl⟩,raw_read k⟩

theorem write_range : WriteBT ts J ↔ ∃ k, J = table k ∧ ts = forestB (k+2) := by
  constructor
  · rintro ⟨⟨f,m,e⟩,r⟩
    obtain ⟨k,_,rfl⟩ := width_root.mp (Option.isSome_iff_exists.mpr ⟨m,e⟩)
    exact ⟨k,(write_packet k).mp r,rfl⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨⟨k+2,Option.isSome_iff_exists.mp (width_root.mpr ⟨k,le_rfl,rfl⟩)⟩,raw_write k⟩

theorem inverse_packet : ReadBT J ts ↔ WriteBT ts J := by rw [read_range,write_range]

theorem read_table (k : ℕ) : readBT (table k) = some (forestB (k+2)) := by
  rw [readBT,if_pos ((lines_root (table k).cols.tail).mpr ⟨k,rfl⟩),scan_table]

theorem write_trees (b : k+2 ≤ fuel) : writeBT fuel (forestB (k+2)) = some (table k) := by
  rw [writeBT,if_pos (width_root.mpr ⟨k,b,rfl⟩),emit_table b]

theorem readBT_spec : readBT J = some ts ↔ ReadBT J ts := by
  rw [read_range];constructor
  · intro e
    have l : lines J.cols.tail 0 = true := by
      unfold readBT at e;split at e
      · assumption
      contradiction
    have f : scanTable J = some ts := by rwa [readBT,if_pos l] at e
    have root : J = forest ([]::J.cols.tail) := by
      obtain ⟨_|⟨(_|_),t⟩⟩ := J <;> first | rfl | contradiction
    obtain ⟨k,g⟩ := (lines_root _).mp l
    rw [g] at root
    rw [root] at f
    exact ⟨k,root,Option.some.inj (f.symm.trans (scan_table k))⟩
  rintro ⟨k,rfl,rfl⟩;exact read_table k

theorem writeBT_range : writeBT fuel ts = some J ↔
    ∃ k, k+2 ≤ fuel ∧ J = table k ∧ ts = forestB (k+2) := by
  constructor
  · intro e
    have s : (measure fuel 0 ts).isSome := by
      unfold writeBT at e;split at e
      · assumption
      contradiction
    obtain ⟨k,b,rfl⟩ := width_root.mp s
    exact ⟨k,b,Option.some.inj (e.symm.trans (write_trees b)),rfl⟩
  rintro ⟨k,b,rfl,rfl⟩;exact write_trees b

theorem writeBT_spec : writeBT fuel ts = some J ↔ WriteBT ts J ∧ J.cols.tail.length ≤ fuel := by
  rw [writeBT_range,write_range];constructor
  · rintro ⟨k,b,rfl,rfl⟩
    exact ⟨⟨k,rfl,rfl⟩,by change (rows 0 (k+1)).length ≤ fuel;rw [rows_length];exact b⟩
  rintro ⟨⟨k,rfl,rfl⟩,b⟩
  change (rows 0 (k+1)).length ≤ fuel at b
  rw [rows_length] at b;exact ⟨k,b,rfl,rfl⟩

theorem inverse : readBT J = some ts ↔ ∃ f, writeBT f ts = some J := by
  rw [readBT_spec,inverse_packet]
  exact ⟨fun w => ⟨_,writeBT_spec.mpr ⟨w,le_rfl⟩⟩,fun ⟨_,e⟩ => (writeBT_spec.mp e).1⟩

end R5ZFullTowerPacket
