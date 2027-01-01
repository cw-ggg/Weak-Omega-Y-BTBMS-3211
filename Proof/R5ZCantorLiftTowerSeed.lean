import R5ZCantorLiftTowerRun
/-! The elementary seed heads remain single-node inputs at every height. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (forward backward)
open Heads (Forward Backward)
open R5ZTipStruct (batch_cons batch_nil resolveTrees forest)
open R5ZStableScanY (line tower line_ok line_read one one_swap run_units yCodec bCodec)
open R5ZStableSeeds (headB encoded)
open R5ZStableLineBT (trees read_head write_trees)
open R5ZFullPairRank (Single)
open Full (Native)
open R5TriProbe (L)

theorem seedY (k : ℕ) : R5ZFullRealY.depth [tower k] = 1 := by
  rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [tower]
  rw [WellFounded.fix_eq]

theorem seedB (k : ℕ) : depth (trees k) = 1 := by
  rw [depth,WellFounded.fix_eq];dsimp only [trees,R5ZStableScanY.unitTree]
  rw [WellFounded.fix_eq]

theorem seedRead (k : ℕ) : bPort.read (headB k) = some (trees k) := by
  have e : R5ZFullTowerBT.inflateHead (headB k) = none := by
    cases h : R5ZFullTowerBT.inflateHead (headB k) with
    | none => rfl
    | some v =>
      obtain ⟨j,l,_⟩ := R5ZFullTowerBT.head_range.mp h
      have u := congrArg (fun t : Forest => (t.cols[1]?.getD []).length) l
      simp [headB,R5ZFullPairRank.headB,R5ZFullPairRank.row,BTBMS.Tree.cols] at u
  have r : R5ZStableLineBT.read (headB k) = some (trees k) := by rw [←encoded];exact read_head _
  simp only [bPort,Full.bPort,e,r];rfl

theorem seedPut (k : ℕ) : bPort.write (trees k) = some (headB k) := by
  have e : R5ZFullTowerPacket.writeBT 1 (trees k) = none := by
    cases h : R5ZFullTowerPacket.writeBT 1 (trees k) with
    | none => rfl
    | some v =>
      obtain ⟨j,l,_⟩ := R5ZFullTowerPacket.writeBT_range.mp h
      omega
  simp only [bPort,Full.bPort,seedB,e,write_trees];rw [←encoded];rfl

theorem seeds (k : ℕ) (r : Forward) (s : Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (line k) = some (headB k) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (headB k) = some (line k) := by
  let f : R5ZTipStruct.Pass Word Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  let g : R5ZTipStruct.Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  have u : resolveTrees yCodec bCodec f (line k) 5 [tower k] = some ([],trees k) := by
    rw [resolveTrees,forest]
    exact batch_cons (run_units yCodec bCodec f _ k (x:=[]) (z:=.empty) (x':=[1])
      (z':=one) rfl one_swap.1) (batch_nil _)
  have v : resolveTrees bCodec yCodec g (headB k) 5 (trees k) = some ([],[tower k]) := by
    rw [resolveTrees,forest]
    exact batch_cons (run_units bCodec yCodec g _ k (x:=.empty) (z:=[]) (x':=one)
      (z':=[1]) rfl one_swap.2) (batch_nil _)
  have first : yPort.read (line k) = some [tower k] := by simp only [yPort,Full.yPort,line_read];rfl
  have fy : yPort.fuel (line k) [tower k] = 5 := by simp [yPort,seedY]
  have fb : bPort.fuel (headB k) (trees k) = 5 := by simp [bPort,seedB]
  constructor
  · change ((yPort.read (line k)).bind fun ts =>
      (resolveTrees yCodec bCodec f (line k) (yPort.fuel (line k) ts) ts).bind
        fun a => bPort.write a.2) = _
    rw [first,Option.bind_some,fy,u,Option.bind_some];exact seedPut k
  change ((bPort.read (headB k)).bind fun ts =>
    (resolveTrees bCodec yCodec g (headB k) (bPort.fuel (headB k) ts) ts).bind
      fun a => yPort.write a.2) = _
  rw [seedRead,Option.bind_some,fb,v,Option.bind_some]
  change yPort.write [tower k] = _
  simp only [yPort,seedY,if_pos (show 1 < 2 by decide)]
  exact R5ZStableLineY.inverse (line_ok k).1 (line_ok k).2 (line_read k)

theorem seed (n k : ℕ) :
    toOrdinary (n+1) [1,k+3] = some (L k) ∧ toWeak (n+1) (L k) = some [1,k+3] ∧
    R5Translator.EqualRank [1,k+3] (L k) := by
  have u : Single [1,k+3] (line k) := ⟨R5ZStableSeeds.fixedY k,R5ZStableSeeds.blocksY k,
    (line_ok k).1,(line_ok k).2,R5ZStableSeeds.supportY k⟩
  have v : Native (L k) (R5ZStableSeeds.headB k) :=
    ⟨R5ZStableSeeds.fixedB k,R5ZStableSeeds.blocksB k,R5ZStableSeeds.realB k,
      R5ZStableSeeds.stableB k,R5ZStableSeeds.treeB k,R5ZStableSeeds.supportB k⟩
  exact ⟨(apply u v (seeds k) n).1,(apply u v (seeds k) n).2,R5Z.Scale.seed k⟩
end R5Z.Cantor.Queries.LiftRun.Tower
