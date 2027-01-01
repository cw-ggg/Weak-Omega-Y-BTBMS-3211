import R5ZCantorLiftFullPort
/-! Full-price and seed branches in the same budgeted recursive program. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 16000
namespace R5Z.Cantor.Queries.LiftRun.Full
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (forward backward)
open R5ZTipStruct (Pass resolveTrees)
open R5ZStableScanY (line yCodec bCodec)
open R5ZYLiftPosition (block)
open R5ZFullPairRank (headB)
open Heads (Forward Backward)

def toOrdinary (n : ℕ) := R5ZOuterFuel.Native.runY yPort bPort n
def toWeak (n : ℕ) := R5ZOuterFuel.Native.runBT yPort bPort n

theorem crossing (p : Bool) (r : Forward) (s : Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (block p.toNat) = some (headB 0 p) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (headB 0 p) = some (block p.toNat) := by
  let f : R5ZTipStruct.Pass Word Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  let g : R5ZTipStruct.Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  obtain ⟨a,_,c⟩ := spelling p
  have h : resolveTrees yCodec bCodec f (block p.toNat) 7 [R5ZFullReadY.tree p] =
      some ([],[R5ZFullReadY.target p]) := by cases p <;> rfl
  have j : resolveTrees bCodec yCodec g (headB 0 p) 7 [R5ZFullReadY.target p] =
      some ([],[R5ZFullReadY.tree p]) := by cases p <;> rfl
  have ry : yPort.read (block p.toNat) = some [R5ZFullReadY.tree p] := by
    simp only [yPort,firstY,R5ZFullReadY.actual];rfl
  have rb : bPort.read (headB 0 p) = some [R5ZFullReadY.target p] := by
    simp only [bPort,firstB];rw [a,c,R5ZFullBTPair.read_head];rfl
  have wy : yPort.write [R5ZFullReadY.tree p] = some (block p.toNat) := by
    simp only [yPort,yWrite,R5ZFullWriteY.write_tree];rfl
  have wb : bPort.write [R5ZFullReadY.target p] = some (headB 0 p) := by
    simp only [bPort,bWrite];rw [a,c,R5ZFullBTPair.write_trees];rfl
  have fy : yPort.fuel (block p.toNat) [R5ZFullReadY.tree p] = 7 := by simp [yPort,firstY]
  have fb : bPort.fuel (headB 0 p) [R5ZFullReadY.target p] = 7 := by simp [bPort,firstB]
  constructor
  · change ((yPort.read (block p.toNat)).bind fun ts =>
      (resolveTrees yCodec bCodec f (block p.toNat) (yPort.fuel (block p.toNat) ts) ts).bind
        fun v => bPort.write v.2) = _
    rw [ry,Option.bind_some,fy,h,Option.bind_some];exact wb
  change ((bPort.read (headB 0 p)).bind fun ts =>
    (resolveTrees bCodec yCodec g (headB 0 p) (bPort.fuel (headB 0 p) ts) ts).bind
      fun v => yPort.write v.2) = _
  rw [rb,Option.bind_some,fb,j,Option.bind_some];exact wy
end R5Z.Cantor.Queries.LiftRun.Full
