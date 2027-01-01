import R5ZCantorLiftSelfPort
/-! Read, translate and reassemble the actual transfer example of §1.3. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace R5Z.Cantor.Queries.LiftRun.Self
open R5ZSelfReadY (w forestY forestB)
open R5ZSelfPassBT (H T)
open R5ZTipDepth (forward backward)
open R5ZTipStruct (resolveTrees)
open R5ZStableScanY (yCodec bCodec)
open R5ZSelfWriteY (budget filled decoded)
open Heads (Forward Backward)

theorem getY : yPort.read w = some forestY := by
  simp only [yPort,nextY,R5ZSelfReadY.actual];rfl

theorem getB : bPort.read H = some forestB := by
  have t : R5ZSelfPacketBT.readBT T = some forestB := R5ZSelfPacketBT.read_table
  simp only [bPort,nextB,R5ZSelfPassBT.inflate_head,Option.bind_some,t];rfl

theorem writeY (n : ℕ) : R5ZSelfWriteY.writeBudget n forestY = if 4 ≤ n then some w else none := by
  rw [←shapes.1,R5ZSelfWriteY.writeBudget,R5ZSelfWriteY.budget]
  split
  · rw [Option.bind_eq_bind,Option.bind_some,R5ZSelfWriteY.filled,Option.bind_eq_bind,Option.bind_some,R5ZSelfWriteY.decoded];rfl
  rfl

theorem putY : yPort.write forestY = some w := by
  simp only [yPort,nextPutY,budgets.1,writeY]
  rfl

theorem putB : bPort.write forestB = some H := by
  have t : R5ZSelfPacketBT.writeBT 4 forestB = some T := R5ZSelfPacketBT.write_trees le_rfl
  simp only [bPort,nextPutB,budgets.2,t,Option.bind_some,R5ZSelfPassBT.deflate_head];rfl

theorem short {n : ℕ} (h : n < 4) : R5ZSelfWriteY.writeBudget n forestY = none ∧
    R5ZSelfPacketBT.writeBT n forestB = none := by
  refine ⟨?_,R5ZSelfPacketBT.insufficient h⟩
  rw [writeY,if_neg h.not_ge]

theorem fuel : yPort.fuel w forestY = 11 ∧ bPort.fuel H forestB = 11 := by
  simp only [yPort,bPort,Tower.yPort,Tower.bPort,budgets,oldY,oldB];exact ⟨rfl,rfl⟩

theorem crossing (r : Forward) (s : Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r w = some H ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s H = some w := by
  let u : R5ZTipStruct.Pass Weak.Word BTBMS.Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  let v : R5ZTipStruct.Pass BTBMS.Forest Weak.Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  have f : resolveTrees yCodec bCodec u w 11 forestY = some ([],forestB) := rfl
  have g : resolveTrees bCodec yCodec v H 11 forestB = some ([],forestY) := rfl
  constructor
  · change ((yPort.read w).bind fun ts =>
      (resolveTrees yCodec bCodec u w (yPort.fuel w ts) ts).bind fun v => bPort.write v.2) = _
    rw [getY,Option.bind_some,fuel.1,f,Option.bind_some];exact putB
  change ((bPort.read H).bind fun ts =>
    (resolveTrees bCodec yCodec v H (bPort.fuel H ts) ts).bind fun v => yPort.write v.2) = _
  rw [getB,Option.bind_some,fuel.2,g,Option.bind_some];exact putY
end R5Z.Cantor.Queries.LiftRun.Self
