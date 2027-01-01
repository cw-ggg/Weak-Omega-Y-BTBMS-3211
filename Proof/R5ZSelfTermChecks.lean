import R5ZSelfTermStrict
import R5ZTowerTermChecks

namespace R5ZSelfTerm.Checks
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF R5ZTipDepth
open LiftRun (yRun bRun)
open LiftRun.Self (source target)
open R5ZSelfReadY (original w forestY)
open R5ZSelfPassBT (B₀ H)
open R5ZFullTerm (needY needB requests atQuery atLetter)
open R5ZStableScanY (sample branch test_head)
open R5ZStableLineBT (bareTrees baseTrees)
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000

/-- 单原子、单字母、空支持且压名不变时，请求表只含字母本身。 -/
theorem single {X : Type} [LinearOrder X] {A : Site X} {F : Face X} {N : Names X}
    {x d : X} (c : A.c.Correct N) (h : Fixed N x) (b : A.q.blocks x = [d])
    (s : A.q.support d = []) (t : A.tree d = .node d (.tail A.empty) (.tail A.empty))
    (l : (A.tree d).height ≤ A.size d) (e : F.dense d = some d) : requests A F x = [d] := by
  have a : atLetter A F d = [d] := by
    rw [atLetter,Named.scan l,t]
    change [d].filterMap F.dense = _
    rw [List.filterMap_cons,e];rfl
  have r : A.q.calls x = [] := by rw [calls,b,List.flatMap_singleton,s]
  unfold requests
  dsimp only
  rw [Table.collect_eq (A.c.read x).bound,R5ZFullPairRank.atom c h]
  change atQuery A F (A.q.width x + 1) x ++ [] = _
  rw [List.append_nil]
  simp only [atQuery,r,b,List.flatMap_nil,List.nil_append,List.flatMap_singleton,a]

theorem requestY : needY original = [w] := by
  have v : Weak.valid original := by
    obtain ⟨a,t,_⟩ := Y.fixed source.fixed
    exact (Weak.valid_iff _).mpr ⟨a,t⟩
  rw [needY,if_pos v]
  apply single (A:=Site.ySite) Codec.words_ok source.fixed source.blocks source.support source.tree
  · exact Site.weak_source.height_le (R5ZYFirst.native_iff.mpr source.fin.1.1)
  apply Heads.weak_model.law.identity _ source.fin.1
  change ∀ t ∈ weak.support w, _
  rw [source.support];simp

theorem requestB : needB B₀ = [H] := by
  apply single (A:=Site.bSite) (d:=H) Codec.forests_ok target.fixed target.blocks target.support target.tree
  · exact Site.ordinary_source.height_le target.real.1
  apply Heads.ordinary_model.law.identity _ target.real
  change ∀ t ∈ ordinary.support H, _
  rw [target.support];simp

theorem empty : children yRun YMachine w = [] ∧ children bRun BMachine H = [] := by
  constructor
  · rw [stable (show yRun.stable w = true from source.stable),inner,
      show YMachine.read w = some forestY from LiftRun.Self.getY]
    simp only [show YMachine.fuel w forestY = 11 from LiftRun.Self.fuel.1];rfl
  rw [stable target.stable,innerB]

theorem start : probeY 0 original = none ∧ checkedBT 0 B₀ = none := by
  constructor
  · rw [probeY_short,readyY,requestY];rfl
  rw [checkedBT_short,and_iff_right native.2.2,readyBT,readyB,requestB];rfl

theorem done (n : ℕ) : probeY (n+1) original = some (some B₀) ∧
    checkedBT (n+1) B₀ = some (some original) := by
  obtain ⟨i,j⟩ := LiftRun.Self.both n
  have a : readyY (n+1) original = true := by
    rw [readyY,requestY,List.all_eq_true,List.forall_mem_singleton,enough_succ,empty.1];simp
  have b : readyB (n+1) B₀ = true := by
    rw [readyB,requestB,List.all_eq_true,List.forall_mem_singleton,enough_succ,empty.2];simp
  have k : candidate (n+1) B₀ = some original := (checked.mp j).1
  have c : readyBT (n+1) B₀ = true := by rw [readyBT,b,again,k];exact a
  rw [probeY,if_pos a,i,checkedBT,if_pos (R5ZPaste.check_iff.mpr native.2.2),probeBT,if_pos c,j]
  exact ⟨rfl,rfl⟩

/-- 旧读端优先，确有调用 [4] 的稳定入口。 -/
theorem read : YMachine.read sample = some [branch] :=
  LiftRun.Self.yExt.read _ _ R5ZTowerTerm.Checks.read

theorem fuel : YMachine.fuel sample [branch] = 5 := by
  change max (R5ZTowerTerm.YMachine.fuel sample [branch]) (2 * LiftRun.Self.depth [branch] + 3) = _
  rw [R5ZTowerTerm.Checks.fuel,branch,R5ZStableScanY.empty,LiftRun.Self.cons,LiftRun.Self.nil]
  rw [LiftRun.Self.depth,WellFounded.fix_eq];rfl

theorem nested : yFace.Fin sample ∧ children yRun YMachine sample = [[4]] := by
  refine ⟨test_head.1,?_⟩
  rw [stable (show yRun.stable sample = true from test_head.2),inner,read]
  simp only [fuel];rfl

theorem short : eval yRun bRun YMachine 1 sample = none := by
  rw [R5ZTowerTerm.eval_iff,Bool.eq_false_iff]
  intro h
  have i := enough_succ.mp h
  rw [nested.2,List.forall_mem_singleton] at i
  contradiction

theorem accepted : eval yRun bRun YMachine 1 [4] = some (some R5ZRenameBT.least) := rfl

theorem rejected : eval yRun bRun YMachine 2 sample = some none := by
  have h : yRun.stable sample = true := test_head.2
  rw [eval,if_pos (stableY sample h)]
  change some (step yRun bRun YMachine (run yRun bRun YMachine 1) sample) = some none
  rw [step,LiftRun.step,if_pos h,R5ZTipDepth.resolve,read,Option.bind_some,fuel]
  have ab : LiftRun.Tower.depth [R5ZStableScanY.ordinary] = 1 := by
    rw [LiftRun.Tower.depth,WellFounded.fix_eq];dsimp only [R5ZStableScanY.ordinary]
    rw [WellFounded.fix_eq]
  have d : LiftRun.Self.depth [R5ZStableScanY.ordinary] = 1 := by
    rw [R5ZStableScanY.ordinary,LiftRun.Self.cons,LiftRun.Self.nil]
    rw [LiftRun.Self.depth,WellFounded.fix_eq];rfl
  change some ((LiftRun.Self.bPort.write [R5ZStableScanY.ordinary]).filter bRun.stable) = some none
  simp only [LiftRun.Self.bPort,LiftRun.Tower.bPort,ab,d];rfl

open R5ZSelfPacketBT (mixed mixedTrees readBT writeBT mixed_read mixed_write)

/-- 包层的真实多根例子。深度只计单支，本例不声称能通过 inflateHead。 -/
theorem siblings : readBT mixed = some mixedTrees ∧ LiftRun.Self.depth mixedTrees = 0 ∧
    writeBT (LiftRun.Self.depth mixedTrees) mixedTrees = none ∧ writeBT 4 mixedTrees = some mixed ∧
    ∀ m n, mixedTrees.flatMap (scan BMachine.src m n).tree = [] := by
  have a : LiftRun.Self.depth mixedTrees = 0 := by rw [LiftRun.Self.depth,WellFounded.fix_eq];rfl
  refine ⟨mixed_read,a,by rw [a];rfl,mixed_write,?_⟩
  intro m n
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z h
  obtain ⟨t,i,j⟩ := List.mem_flatMap.mp h
  exact OrdinaryRead.read (m:=m) mixed_read t i n z j

theorem eight : eval yRun bRun YMachine 1 [4,8] = some none := by
  have s : yRun.stable [4,8] = true := R5ZStableLineY.eight.2.1
  have a : YMachine.read [4,8] = some baseTrees := rfl
  have f : YMachine.fuel [4,8] baseTrees = 5 := by
    change max (2 * R5ZFullRealY.depth baseTrees + 3) (2 * LiftRun.Self.depth baseTrees + 3) = _
    rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [baseTrees,R5ZStableScanY.unitTree]
    rw [WellFounded.fix_eq,LiftRun.Self.cons,LiftRun.Self.nil];rfl
  have u : children yRun YMachine [4,8] = [] := by rw [stable s,inner,a];simp only [f];rfl
  rw [eval,if_pos (enough_succ.mpr (by simp [u]))]
  change some (step yRun bRun YMachine (run yRun bRun YMachine 0) [4,8]) = some none
  rw [step,LiftRun.step,if_pos s,R5ZTipDepth.resolve,a,Option.bind_some,f]
  have d : LiftRun.Tower.depth bareTrees = 1 := by
    rw [LiftRun.Tower.depth,WellFounded.fix_eq];dsimp only [bareTrees,R5ZStableScanY.unitTree]
    rw [WellFounded.fix_eq]
  have l : LiftRun.Self.depth bareTrees = 1 := by
    rw [bareTrees,R5ZStableScanY.unitTree,LiftRun.Self.cons,LiftRun.Self.nil];rfl
  change some ((LiftRun.Self.bPort.write bareTrees).filter bRun.stable) = some none
  simp only [LiftRun.Self.bPort,LiftRun.Tower.bPort,d,l];rfl

open R5ZSiteTwo (eight_fixed eight_blocks)

theorem remaining : Fixed Y [1,2,4,8] ∧ ∀ n, LiftRun.Self.toOrdinary n [1,2,4,8] = none := by
  refine ⟨eight_fixed,fun n => ?_⟩
  let g := run yRun bRun YMachine n
  have bad : Heads.letterY g [4,8] [] = none :=
    letter_none (A:=Site.ySite) (D:=Site.bSite) (F:=yFace) (G:=bFace) (d:=[4,8])
      rfl rfl ((eval_reject.mp eight).2 n) []
  change checkY (Heads.letterY g) _ = _
  unfold checkY
  split
  · exact atom_none Codec.words_ok weak_step eight_fixed eight_blocks rfl bad _
  rfl
end R5ZSelfTerm.Checks
