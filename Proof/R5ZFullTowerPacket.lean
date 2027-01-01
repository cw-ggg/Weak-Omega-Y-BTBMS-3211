import R5ZFullTowerPacketRange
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

/-- 不依赖形状检查器的包层主结论。 -/
theorem actual (k : ℕ) :
    (∀ ts, RawRead (table k) ts ↔ ts = forestB (k+2)) ∧
    (∀ J, RawWrite (forestB (k+2)) J ↔ J = table k) ∧
    scanTable (table k) = some (forestB (k+2)) ∧
    ∀ f, k+2 ≤ f → emitTable f (forestB (k+2)) = some (table k) :=
  ⟨fun _ => read_packet k,fun _ => write_packet k,scan_table k,fun _ b => emit_table b⟩

theorem roundtrip (k : ℕ) :
    (readBT (table k)).bind (writeBT (k+2)) = some (table k) ∧
    (writeBT (k+2) (forestB (k+2))).bind readBT = some (forestB (k+2)) := by
  rw [read_table,write_trees le_rfl,Option.bind_some,Option.bind_some,read_table,write_trees le_rfl]
  exact ⟨rfl,rfl⟩

open R5ZTipStruct (resolveTrees)
open R5ZStableScanY (yCodec bCodec go back)
open R5ZFullReadY (forestY)

/-- 接上弱侧实头读取和两次换树。两向内头回调均任意。 -/
theorem swap (k : ℕ) :
    ∃ d, LetterRun.entry (R5ZYLiftPosition.b (k+2)) = [d] ∧
    R5ZFullReadY.read d = some (forestY (k+2)) ∧
    (∀ r, ((R5ZFullReadY.read d).bind (resolveTrees yCodec bCodec (go r) d (2*(k+2)+3))).bind
      (fun out => (writeBT (k+2) out.2).map (out.1,·)) = some ([],table k)) ∧
    ∀ q h, (readBT (table k)).bind (resolveTrees bCodec yCodec (back q) h (2*(k+2)+3)) =
      some ([],forestY (k+2)) := by
  obtain ⟨d,j,_,_,_,_,a,f,g⟩ := R5ZFullReadY.roundtrip (n:=k+2) (by omega)
  refine ⟨d,j,a,?_,?_⟩
  · intro r;rw [f,Option.bind_some];simp only [write_trees le_rfl];rfl
  intro q h;rw [read_table,Option.bind_some];exact g q h

end R5ZFullTowerPacket
