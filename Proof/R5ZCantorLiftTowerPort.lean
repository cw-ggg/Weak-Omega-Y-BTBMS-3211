import R5ZCantorLiftFullRun
import R5ZFullRealY
import R5ZFullTowerBT
import R5ZFullTowerPacket
/-! A variable budget for the odd chains of the two readers. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open Weak (Word)
open BTBMS (Forest)
open R5ZTipStruct (Tree Tip)
open R5ZTipDepth (Port)
open R5ZFullReadY (forestY forestB tower tower_succ)
open R5ZFullPairRank (headB target)
open R5ZFullTowerBT (inflateHead deflateHead inflate_head deflate_head)
open R5ZFullTowerPacket (readBT writeBT read_table write_trees)
open R5ZStableScanY (one)

def depth : List (Tree Forest) → ℕ :=
  WellFounded.fix (measure (sizeOf (α := List (Tree Forest)))).wf (C := fun _ => ℕ)
    fun ts recur => match ts with
      | [.mk (.odd _ _ hs) _] => recur hs (by
          change sizeOf hs < sizeOf _
          rw [List.cons.sizeOf_spec,Tree.mk.sizeOf_spec,Tip.odd.sizeOf_spec]
          omega) + 1
      | _ => 0

theorem depth_tower (n k i : ℕ) : depth (tower .empty one n k i) = k := by
  induction k generalizing i with
  | zero => rw [depth,WellFounded.fix_eq];rfl
  | succ k ih =>
    rw [tower_succ,depth,WellFounded.fix_eq]
    exact congrArg Nat.succ (ih (i+1))

theorem depthB (n : ℕ) : depth (forestB n) = n := depth_tower n n 0

def yPort : Port Word where
  read := Full.yPort.read
  write ts := if R5ZFullRealY.depth ts < 2 then R5ZStableLineY.writeY ts else R5ZFullRealY.writeY ts
  key := Tip.k
  depth := 2
  fuel _ ts := 2 * R5ZFullRealY.depth ts + 3

def bPort : Port Forest where
  read d := (inflateHead d).bind readBT <|> Full.bPort.read d
  write ts := (writeBT (depth ts) ts).bind deflateHead <|> Full.bPort.write ts
  key := Tip.k
  depth := 2
  fuel _ ts := 2 * depth ts + 3

theorem table (k : ℕ) : R5ZFullTowerBT.table k = R5ZFullTowerPacket.table k := rfl

theorem getB (k : ℕ) : bPort.read (headB k true) = some (forestB (k+2)) := by
  simp only [bPort,inflate_head,table,Option.bind_some,read_table];rfl

theorem putB (k : ℕ) : bPort.write (forestB (k+2)) = some (headB k true) := by
  simp only [bPort,depthB,write_trees le_rfl,Option.bind_some,← table,deflate_head];rfl
end R5Z.Cantor.Queries.LiftRun.Tower
