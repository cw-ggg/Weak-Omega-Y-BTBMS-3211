import R5ZCantorLiftFullHead
/-! Seed inputs take the original path on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Full
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (forward backward)
open R5ZTipStruct (resolveTrees)
open R5ZStableScanY (line yCodec bCodec line_read)
open R5ZStableSeeds (headB)
open Heads (Forward Backward)

private theorem priority {α β : Type} {a : Option α} {f g : α → Option β} {y : β}
    (h : a.bind f = some y) :
    a.bind (fun v => f v <|> g v) = some y := by
  cases a with
  | none => cases h
  | some x =>
    change f x = some y at h
    change (f x <|> g x) = some y
    rw [h];rfl

theorem seeds (k : ℕ) (r : Forward) (s : Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (line k) = some (headB k) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (headB k) = some (line k) := by
  let f : R5ZTipStruct.Pass Word Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  let g : R5ZTipStruct.Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  have rb : R5ZStableLineBT.read (headB k) = some (R5ZStableLineBT.trees k) := by
    rw [←R5ZStableSeeds.encoded];exact R5ZStableLineBT.read_head k
  constructor
  · have e := Line.send r k
    change ((R5ZStableScanY.read (line k)).bind fun l =>
      (resolveTrees yCodec bCodec f (line k) 5 l).bind fun v => R5ZStableLineBT.write v.2) = _ at e
    rw [line_read,Option.bind_some] at e
    change ((yPort.read (line k)).bind fun ts =>
      (resolveTrees yCodec bCodec f (line k) (yPort.fuel (line k) ts) ts).bind
        fun v => bPort.write v.2) = _
    simp only [yPort,line_read]
    exact priority (g:=fun v => R5ZFullBTPair.write v.2) e
  have e := Line.receive s k
  change ((R5ZStableLineBT.read (headB k)).bind fun l =>
    (resolveTrees bCodec yCodec g (headB k) 5 l).bind fun v => R5ZStableLineY.writeY v.2) = _ at e
  rw [rb,Option.bind_some] at e
  change ((bPort.read (headB k)).bind fun ts =>
    (resolveTrees bCodec yCodec g (headB k) (bPort.fuel (headB k) ts) ts).bind
      fun v => yPort.write v.2) = _
  simp only [bPort,rb]
  exact priority (g:=fun v => R5ZFullWriteY.writeY v.2) e
end R5Z.Cantor.Queries.LiftRun.Full
