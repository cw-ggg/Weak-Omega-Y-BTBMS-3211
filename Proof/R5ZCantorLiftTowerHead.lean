import R5ZCantorLiftTowerPort
/-! The temporary ordinary table is passed between the physical and packet stages. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open Weak (Word)
open BTBMS (Forest)
open R5ZTipStruct (resolveTrees)
open R5ZTipDepth (forward backward)
open R5ZFullReadY (forestY forestB tower_change)
open R5ZFullPairRank (headB Single)
open R5ZStableScanY (yCodec bCodec one one_swap)
open R5ZYLiftPosition (b)
open Heads (Forward Backward)
variable {k : ℕ} {w : Word}

theorem getY (a : Single (b (k+2)) w) : yPort.read w = some (forestY (k+2)) := by
  obtain ⟨v,j,l,_,u,_,_,_,_,_,_,_,h⟩ := R5ZYLiftPosition.all_calls (n:=k+2) (by omega)
  have p : R5Z.LetterRun.entry (b (k+2)) = [w] := a.blocks
  obtain rfl := List.singleton_inj.mp (p.symm.trans j)
  have e := R5ZFullReadY.read_spine (by omega : 1 ≤ k+2) l u p
  simp only [yPort,Full.yPort,h,e];rfl

theorem putY (a : Single (b (k+2)) w) : yPort.write (forestY (k+2)) = some w := by
  simp only [yPort,R5ZFullRealY.depth_family,if_neg (by omega : ¬k+2 < 2)]
  exact R5ZFullRealY.write_all (by omega : 1 ≤ k+2) a.blocks

theorem crossing (a : Single (b (k+2)) w) (r : Forward) (s : Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r w = some (headB k true) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (headB k true) = some w := by
  let f : R5ZTipStruct.Pass Word Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  let g : R5ZTipStruct.Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  have h : resolveTrees yCodec bCodec f w (2*(k+2)+3) (forestY (k+2)) =
      some ([],forestB (k+2)) :=
    tower_change yCodec bCodec f _ (x:=[]) (z:=.empty) (unit:=[1]) (unit':=one)
      rfl one_swap.1 _ _ _
  have j : resolveTrees bCodec yCodec g (headB k true) (2*(k+2)+3) (forestB (k+2)) =
      some ([],forestY (k+2)) :=
    tower_change bCodec yCodec g _ (x:=.empty) (z:=[]) (unit:=one) (unit':=[1])
      rfl one_swap.2 _ _ _
  have fy : yPort.fuel w (forestY (k+2)) = 2*(k+2)+3 := by
    simp only [yPort,R5ZFullRealY.depth_family]
  have fb : bPort.fuel (headB k true) (forestB (k+2)) = 2*(k+2)+3 := by simp only [bPort,depthB]
  constructor
  · change ((yPort.read w).bind fun ts =>
      (resolveTrees yCodec bCodec f w (yPort.fuel w ts) ts).bind fun v => bPort.write v.2) = _
    rw [getY a,Option.bind_some,fy,h,Option.bind_some];exact putB k
  change ((bPort.read (headB k true)).bind fun ts =>
    (resolveTrees bCodec yCodec g (headB k true) (bPort.fuel (headB k true) ts) ts).bind
      fun v => yPort.write v.2) = _
  rw [getB,Option.bind_some,fb,j,Option.bind_some];exact putY a
end R5Z.Cantor.Queries.LiftRun.Tower
