import R5ZTowerTerm
import R5ZSiteTwoCut

namespace R5ZTowerTerm.Checks
open R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Tower (toOrdinary toWeak)
open R5ZStableScanY (sample branch test_head actual)
open R5ZStableLineBT (bareTrees baseTrees)
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
set_option maxHeartbeats 4500000
set_option maxRecDepth 21000

theorem eight : yFace.Fin [4,8] ∧ children yRun YMachine [4,8] = [] ∧
    eval yRun bRun YMachine 1 [4,8] = some none := by
  have s : yRun.stable [4,8] = true := R5ZStableLineY.eight.2.1
  have a : YMachine.read [4,8] = some baseTrees := by rfl
  have f : YMachine.fuel [4,8] baseTrees = 5 := by
    change 2 * R5ZFullRealY.depth baseTrees + 3 = 5
    rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [baseTrees,R5ZStableScanY.unitTree]
    rw [WellFounded.fix_eq];rfl
  have u : children yRun YMachine [4,8] = [] := by rw [stable s,inner,a];simp only [f];rfl
  refine ⟨R5ZStableLineY.eight.1,u,?_⟩
  rw [eval,if_pos (enough_succ.mpr (by simp [u]))]
  change some (step yRun bRun YMachine (run yRun bRun YMachine 0) [4,8]) = some none
  rw [step,LiftRun.step,if_pos s,R5ZTipDepth.resolve,a,Option.bind_some,f]
  have w : YMachine.write bareTrees = none := by
    change LiftRun.Tower.bPort.write bareTrees = none
    have d : LiftRun.Tower.depth bareTrees = 1 := by
      rw [LiftRun.Tower.depth,WellFounded.fix_eq];dsimp only [bareTrees,R5ZStableScanY.unitTree]
      rw [WellFounded.fix_eq]
    simp only [LiftRun.Tower.bPort,d]; rfl
  change some ((YMachine.write bareTrees).filter bRun.stable) = some none
  rw [w]; rfl

theorem read : YMachine.read sample = some [branch] := by
  change (R5ZStableScanY.read sample <|> _) = _
  rw [actual]; rfl

theorem fuel : YMachine.fuel sample [branch] = 5 := by
  change 2 * R5ZFullRealY.depth [branch] + 3 = 5
  rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [branch]
  rw [WellFounded.fix_eq]; rfl

theorem nested : yFace.Fin sample ∧ children yRun YMachine sample = [[4]] := by
  refine ⟨test_head.1,?_⟩
  rw [stable (show yRun.stable sample = true from test_head.2),inner,read]
  simp only [fuel]
  rfl

theorem short : eval yRun bRun YMachine 1 sample = none := by
  have h : enough yRun YMachine 1 sample ≠ true := fun e => by
    have a := enough_succ.mp e
    rw [nested.2] at a
    have u := a [4] List.mem_cons_self
    contradiction
  rw [eval,if_neg h]

theorem accepted : eval yRun bRun YMachine 1 [4] = some (some R5ZRenameBT.least) := by
  rw [eval,if_pos (by rfl)]
  rfl

theorem rejected : eval yRun bRun YMachine 2 sample = some none := by
  have h : yRun.stable sample = true := test_head.2
  rw [eval,if_pos (stableY sample h)]
  change some (step yRun bRun YMachine (run yRun bRun YMachine 1) sample) = some none
  rw [step,LiftRun.step,if_pos h,R5ZTipDepth.resolve,read,Option.bind_some,fuel]
  have ab : LiftRun.Tower.depth [R5ZStableScanY.ordinary] = 1 := by
    rw [LiftRun.Tower.depth,WellFounded.fix_eq];dsimp only [R5ZStableScanY.ordinary]
    rw [WellFounded.fix_eq]
  change some ((LiftRun.Tower.bPort.write [R5ZStableScanY.ordinary]).filter bRun.stable) = some none
  simp only [LiftRun.Tower.bPort,ab]; rfl

theorem failures : limit yRun bRun YMachine [4,8] = none ∧ limit yRun bRun YMachine sample = none := by
  constructor
  · have i : enough yRun YMachine 1 [4,8] = true := enough_succ.mpr (by simp [eight.2.1])
    exact Option.some.inj ((covered i).symm.trans eight.2.2)
  exact Option.some.inj ((covered (stableY sample test_head.2)).symm.trans rejected)

open R5Z.Cantor (Codec Y leaves accepts Named)
open R5ZSiteTwo (eight_fixed eight_blocks)

theorem whole : Fixed Y [1,2,4,8] ∧ decideY [1,2,4,8] = none := by
  refine ⟨eight_fixed,?_⟩
  let g := Heads.letterY (limit yRun bRun YMachine)
  have no : g [4,8] [] = none := by
    have e : (yFace.dense [4,8]).bind (limit yRun bRun YMachine) = none := failures.1
    simp only [g,Heads.letterY,Site.transportY,Site.letter,Site.direct]
    have nil_map (f k : R5Z.Cantor.Weak.Word → Option BTBMS.Forest) (z : f [4,8] = none) :
        Named.mapAt f k 3 (.node [4,8] (.tail []) (.tail [])) = none := by
      change Named.mapStep f k (Named.mapAt f k 2) (.node [4,8] (.tail []) (.tail [])) = none
      rw [Named.mapStep,z]; rfl
    rw [show Site.ySite.tree [4,8] = .node [4,8] (.tail []) (.tail []) from rfl,
      show Site.ySite.size [4,8] = 3 from rfl,nil_map]
    · rfl
    change ((yFace.dense [4,8]).bind (limit yRun bRun YMachine)).bind _ = none
    rw [e]; rfl
  rw [decideY,(outerY _ le_rfl).2]
  change checkY g _ = _
  unfold checkY
  split
  · unfold towardBT R5Z.Cantor.Queries.value Codec.move
    have f : weak.convert g R5ZSupportBT.joinLetters [1,2,4,8] = none := by
      rw [weak_step.equation _ _ eight_fixed,prepare,eight_blocks,List.mapM_cons,applyBlock,
        show weak.support [4,8] = [] from rfl,List.mapM_nil,Option.pure_def,Option.bind_some,no];rfl
    cases e : R5Z.Cantor.changeNames (weak.convert g R5ZSupportBT.joinLetters)
        (Codec.words.read [1,2,4,8]) with
    | none => rfl
    | some t =>
      have i : [1,2,4,8] ∈ leaves (Codec.words.read [1,2,4,8]).term := by
        rw [R5ZFullPairRank.atom Codec.words_ok eight_fixed];exact List.mem_cons_self
      obtain ⟨_,h⟩ := accepts.mp ⟨t,e⟩ _ i
      rw [f] at h;contradiction
  rfl

theorem all_fail (n : ℕ) : toOrdinary n [1,2,4,8] = none := by
  cases e : toOrdinary n [1,2,4,8] with
  | none => rfl
  | some y =>
    have k := decideY_graph.mpr ⟨n,e⟩
    rw [whole.2] at k; contradiction

theorem diagonal (k : ℕ) :
    decideY (b (k+2)) = some (target k true) ∧ decideBT (target k true) = some (b (k+2)) := by
  obtain ⟨e,h⟩ := LiftRun.Tower.diagonal 0 k
  exact ⟨decideY_graph.mpr ⟨1,e⟩,decideBT_graph.mpr
    ⟨⟨_,(R5ZFullPairRank.raw k true).symm⟩,1,h⟩⟩
end R5ZTowerTerm.Checks
