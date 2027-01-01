import R5ZHullBasisOrder
import R5ZCantorLiftHull
import R5ZCantorLiftFullRun

/-! 空支撑实头上的两个基、双向严格保序与回读。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Cantor.Queries.LiftRun.HullBasis
open Weak (Word)
open BTBMS (Forest)
open R5ZHeadWF (yFace bFace)
open R5ZStableScanY (line line_ok)
open R5ZStableSeeds (headB)
open R5ZYLiftPosition (block)
open R5ZTipDepth (forward backward)
open Full (yPort bPort)

noncomputable abbrev f := R5ZTipDepth.limit yRun bRun (forward yPort bPort)
noncomputable abbrev g := R5ZTipDepth.limit bRun yRun (backward bPort yPort)

theorem readyY (i : ℕ) : yRun.Level yFace 0 (y i) ∧ yFace.q.support (y i) = [] := by
  have seed (k : ℕ) : yRun.Level yFace 0 (line k) ∧ yFace.q.support (line k) = [] :=
    ⟨line_ok k,R5ZStableSeeds.supportY k⟩
  have pair (p : Bool) : yRun.Level yFace 0 (block p.toNat) ∧ yFace.q.support (block p.toNat) = [] :=
    let a := R5ZFullPairRank.single p
    ⟨⟨a.fin,a.stable⟩,a.support⟩
  match i with
  | 0 => exact seed 0
  | 1 => exact pair false
  | 2 => exact pair true
  | k+3 => exact seed (k+1)

theorem readyB (i : ℕ) : bRun.Level bFace 0 (b i) ∧ bFace.q.support (b i) = [] := by
  have seed (k : ℕ) : bRun.Level bFace 0 (headB k) ∧ bFace.q.support (headB k) = [] :=
    ⟨⟨R5ZStableSeeds.finiteB k,R5ZStableSeeds.stableB k⟩,R5ZStableSeeds.supportB k⟩
  have pair (p : Bool) : bRun.Level bFace 0 (R5ZFullPairRank.headB 0 p) ∧
      bFace.q.support (R5ZFullPairRank.headB 0 p) = [] :=
    ⟨⟨R5ZFullPairRank.finiteB 0 p,R5ZFullPairRank.stableB 0 p⟩,R5ZFullPairRank.supportB 0 p⟩
  match i with
  | 0 => exact seed 0
  | 1 => exact pair false
  | 2 => exact pair true
  | k+3 => exact seed (k+1)

theorem basis_empty {α : Type} [LinearOrder α] {A : LiftRun α} {F : Face α} {N : Names α}
    {h : ℕ → α} (a : F.Model N) (k : ∀ i, A.Level F 0 (h i) ∧ F.q.support (h i) = []) :
    Basis A F N (fun x => ∃ i, h i = x) where
  stable := by rintro _ ⟨i,rfl⟩; exact (k i).1
  inv := by
    rintro _ ⟨i,rfl⟩ r _ z e _
    have t := a.law.identity _ (level_zero.mp (k i).1).1.1 r (by rw [(k i).2];simp)
    exact ⟨i,Option.some.inj (t.symm.trans e)⟩

theorem basisY : Basis yRun yFace Y U := basis_empty Heads.weak_model readyY
theorem basisB : Basis bRun bFace B V := basis_empty Heads.ordinary_model readyB

theorem run1 (i : ℕ) :
    R5ZTipDepth.run yRun bRun (forward yPort bPort) 1 (y i) = some (b i) ∧
    R5ZTipDepth.run bRun yRun (backward bPort yPort) 1 (b i) = some (y i) := by
  let r := R5ZTipDepth.run yRun bRun (forward yPort bPort) 0
  let s := R5ZTipDepth.run bRun yRun (backward bPort yPort) 0
  have h : R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (y i) = some (b i) ∧
      R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (b i) = some (y i) := by
    match i with
    | 0 => exact Full.seeds 0 r s
    | 1 => exact Full.crossing false r s
    | 2 => exact Full.crossing true r s
    | k+3 => exact Full.seeds (k+1) r s
  have a := (level_zero.mp (readyY i).1).2
  have c := (level_zero.mp (readyB i).1).2
  constructor
  · change R5ZTipDepth.step yRun bRun (forward yPort bPort) r (y i) = _
    rw [R5ZTipDepth.step,step,if_pos a,h.1,Option.filter_some,c];rfl
  change R5ZTipDepth.step bRun yRun (backward bPort yPort) s (b i) = _
  rw [R5ZTipDepth.step,step,if_pos c,h.2,Option.filter_some,a];rfl

theorem up : ∀ x, U x → ∃ d, R5ZTipDepth.run yRun bRun (forward yPort bPort) 1 x = some d := by
  rintro _ ⟨i,rfl⟩
  exact ⟨b i,(run1 i).1⟩

theorem down : ∀ d, V d → ∃ x, R5ZTipDepth.run bRun yRun (backward bPort yPort) 1 d = some x := by
  rintro _ ⟨i,rfl⟩
  exact ⟨y i,(run1 i).2⟩

theorem results (i : ℕ) : f (y i) = some (b i) ∧ g (b i) = some (y i) :=
  ⟨R5ZTipDepth.success.mpr ⟨1,(run1 i).1⟩,R5ZTipDepth.success.mpr ⟨1,(run1 i).2⟩⟩

theorem segmentY : Segment yFace bFace U V f where
  out := by
    rintro _ ⟨i,rfl⟩
    refine ⟨b i,(results i).1,⟨i,rfl⟩,?_⟩
    rw [(readyY i).2,(readyB i).2];rfl
  lt := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l _ _ e t
    rw [← Option.some.inj ((results i).1.symm.trans e),← Option.some.inj ((results j).1.symm.trans t)]
    exact (compare i j).mp l

theorem segmentB : Segment bFace yFace V U g where
  out := by
    rintro _ ⟨i,rfl⟩
    refine ⟨y i,(results i).2,⟨i,rfl⟩,?_⟩
    rw [(readyB i).2,(readyY i).2];rfl
  lt := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l _ _ e t
    rw [← Option.some.inj ((results i).2.symm.trans e),← Option.some.inj ((results j).2.symm.trans t)]
    exact (compare i j).mpr l

theorem returnsY : Returns U f g := by
  rintro _ ⟨i,rfl⟩ _ e
  rw [← Option.some.inj ((results i).1.symm.trans e)]
  exact (results i).2

theorem returnsB : Returns V g f := by
  rintro _ ⟨i,rfl⟩ _ e
  rw [← Option.some.inj ((results i).2.symm.trans e)]
  exact (results i).1

theorem seed (k : ℕ) : f (line k) = some (headB k) ∧ g (headB k) = some (line k) := by
  cases k with
  | zero => exact results 0
  | succ k => exact results (k+3)

theorem pair (p : Bool) : f (block p.toNat) = some (R5ZFullPairRank.headB 0 p) ∧
    g (R5ZFullPairRank.headB 0 p) = some (block p.toNat) := by
  cases p
  · exact results 1
  exact results 2

theorem supportY {x : Word} (h : U x) : yFace.q.support x = [] := by
  obtain ⟨i,rfl⟩ := h
  exact (readyY i).2

theorem supportB {x : Forest} (h : V x) : bFace.q.support x = [] := by
  obtain ⟨i,rfl⟩ := h
  exact (readyB i).2

/- 两个普通写入分支均拒收空尾的单根。反向的普通读入也失败。 -/
theorem eight : f [4,8] = none ∧ g (R5ZStableInflate.letter 0) = none := by
  have a : yRun.stable [4,8] = true := R5ZStableLineY.eight.2.1
  have c : bRun.stable (R5ZStableInflate.letter 0) = true := R5ZStableLineBT.bare_roundtrip.2.1
  constructor
  · rw [f,R5ZTipDepth.equation,R5ZTipDepth.step,step,if_pos a]
    rfl
  rw [g,R5ZTipDepth.equation,R5ZTipDepth.step,step,if_pos c]
  rfl

theorem excludes_eight {P : Word → Prop} {Q : Forest → Prop} (a : Segment yFace bFace P Q f) :
    ¬ P [4,8] := by
  intro h
  obtain ⟨_,e,_⟩ := a.out _ h
  rw [eight.1] at e
  contradiction
end R5Z.Cantor.Queries.LiftRun.HullBasis
