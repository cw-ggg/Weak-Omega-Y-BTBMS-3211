import R5ZCantorLiftExecution
import R5ZCantorLiftLineGraph
import R5ZFullReadYSwap
import R5ZFullWriteYPair
import R5ZFullBTPairRun
import R5ZFullPairRankOuter
/-! Ports for the first full-price case and the single-odd-tree case.
    Select a forest budget by the successful reader, with no table of paired inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
namespace R5Z.Cantor.Queries.LiftRun.Full
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (Port)
open R5ZTipStruct (Tree Tip)
open R5ZYLiftPosition (block sourceAt)
open R5ZStableScanY (line tower)
open R5ZFullPairRank (headB target)

def yPort : Port Word where
  read x := R5ZStableScanY.read x <|> R5ZFullReadY.read x
  write ts := R5ZStableLineY.writeY ts <|> R5ZFullWriteY.writeY ts
  key := Tip.k
  depth := 2
  fuel w _ := if (R5ZStableScanY.read w).isSome then 5 else 7

def bPort : Port Forest where
  read x := R5ZStableLineBT.read x <|> R5ZFullBTPair.read x
  write ts := R5ZStableLineBT.write ts <|> R5ZFullBTPair.write ts
  key := Tip.k
  depth := 2
  fuel d _ := if (R5ZStableLineBT.read d).isSome then 5 else 7

theorem firstY (p : Bool) : R5ZStableScanY.read (block p.toNat) = none := by
  obtain ⟨_,f,s⟩ := R5ZYLiftPosition.actual_head p
  exact (R5ZYLiftPosition.full_case (p:=p) (List.prefix_refl _) f s).2.2

theorem firstB (p : Bool) : R5ZStableLineBT.read (headB 0 p) = none := by cases p <;> rfl

theorem yWrite (p : Bool) : R5ZStableLineY.writeY [R5ZFullReadY.tree p] = none := by
  cases p <;> rfl

theorem bWrite (p : Bool) : R5ZStableLineBT.write [R5ZFullReadY.target p] = none := by
  cases p <;> rfl

theorem spelling (p : Bool) : headB 0 p = R5ZFullBTPair.head 0 p ∧
    target 0 p = R5ZFullBTPair.original 0 p ∧
    [R5ZFullReadY.target p] = R5ZFullBTPair.trees 0 p := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩
end R5Z.Cantor.Queries.LiftRun.Full
