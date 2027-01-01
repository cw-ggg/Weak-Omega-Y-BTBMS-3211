import R5ZTowerBasisOrder
import R5ZHullBasis
import R5ZCantorLiftTowerSeed

/-! 空支撑的稳定头和双向一次运行。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun.TowerBasis
open Weak (Word)
open BTBMS (Forest)
open R5ZHeadWF (yFace bFace)
open R5ZStableScanY (line)
open R5ZStableSeeds (headB)
open R5ZYLiftPosition (block)
open R5ZTipDepth (forward backward)
open Tower (yPort bPort)

noncomputable abbrev f := R5ZTipDepth.limit yRun bRun (forward yPort bPort)
noncomputable abbrev g := R5ZTipDepth.limit bRun yRun (backward bPort yPort)

theorem readyY (i : Index) : yRun.Level yFace 0 (y i) ∧ yFace.q.support (y i) = [] := by
  unfold y
  rcases ofLex i with (_|_|k)|k
  · exact HullBasis.readyY 0
  · exact HullBasis.readyY 1
  · have h := (actual k).1
    exact ⟨⟨h.fin,h.stable⟩,h.support⟩
  exact HullBasis.readyY (k+3)

theorem readyB (i : Index) : bRun.Level bFace 0 (b i) ∧ bFace.q.support (b i) = [] := by
  unfold b
  rcases ofLex i with (_|_|k)|k
  · exact HullBasis.readyB 0
  · exact HullBasis.readyB 1
  · exact ⟨⟨R5ZFullPairRank.finiteB k true,R5ZFullPairRank.stableB k true⟩,
      R5ZFullPairRank.supportB k true⟩
  exact HullBasis.readyB (k+3)

theorem basis_empty {α : Type} [LinearOrder α] {A : LiftRun α} {F : Face α} {N : Names α}
    {h : Index → α} (a : F.Model N) (k : ∀ i, A.Level F 0 (h i) ∧ F.q.support (h i) = []) :
    Basis A F N (fun x => ∃ i, h i = x) where
  stable := by rintro _ ⟨i,rfl⟩; exact (k i).1
  inv := by
    rintro _ ⟨i,rfl⟩ r _ z e _
    have t := a.law.identity _ (level_zero.mp (k i).1).1.1 r (by rw [(k i).2];simp)
    exact ⟨i,Option.some.inj (t.symm.trans e)⟩

theorem basisY : Basis yRun yFace Y U := basis_empty Heads.weak_model readyY
theorem basisB : Basis bRun bFace B V := basis_empty Heads.ordinary_model readyB

/- 139 的原字运行已知。这里单独保留两侧实头上的 resolve 等式。 -/
theorem resolve_nine (r : Heads.Forward) (s : Heads.Backward) :
    R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (block 0) = some (R5ZFullPairRank.headB 0 false) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (R5ZFullPairRank.headB 0 false) = some (block 0) := by
  have ay : R5ZFullRealY.depth [R5ZFullReadY.tree false] = 2 := by
    rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [R5ZFullReadY.tree]
    rw [WellFounded.fix_eq];dsimp only [R5ZFullReadY.inner]
    rw [WellFounded.fix_eq]
  have ab : Tower.depth [R5ZFullReadY.target false] = 2 := by
    rw [Tower.depth,WellFounded.fix_eq];dsimp only [R5ZFullReadY.target]
    rw [WellFounded.fix_eq];dsimp
    rw [WellFounded.fix_eq]
  have i : bPort.read (R5ZFullPairRank.headB 0 false) = some [R5ZFullReadY.target false] := by rfl
  have j : bPort.write [R5ZFullReadY.target false] = some (R5ZFullPairRank.headB 0 false) := by
    simp only [bPort,ab];rfl
  have u : yPort.read (block 0) = some [R5ZFullReadY.tree false] := by
    change Full.yPort.read (block false.toNat) = _
    simp only [Full.yPort,Full.firstY,R5ZFullReadY.actual];rfl
  have v : yPort.write [R5ZFullReadY.tree false] = some (block 0) := by
    simp only [yPort,
      R5ZFullRealY.writeY,ay]
    exact R5ZFullWriteY.write_tree false
  constructor
  · unfold R5ZTipDepth.resolve
    change ((yPort.read _).bind _) = _
    rw [u,Option.bind_some]
    simp only [forward,bPort,yPort,ay] at j ⊢
    exact j
  unfold R5ZTipDepth.resolve
  change ((bPort.read _).bind _) = _
  rw [i,Option.bind_some]
  simp only [backward,bPort,yPort,ab] at v ⊢
  exact v

theorem run1 (i : Index) :
    R5ZTipDepth.run yRun bRun (forward yPort bPort) 1 (y i) = some (b i) ∧
    R5ZTipDepth.run bRun yRun (backward bPort yPort) 1 (b i) = some (y i) := by
  let r := R5ZTipDepth.run yRun bRun (forward yPort bPort) 0
  let s := R5ZTipDepth.run bRun yRun (backward bPort yPort) 0
  have h : R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (y i) = some (b i) ∧
      R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (b i) = some (y i) := by
    unfold y b
    rcases ofLex i with (_|_|k)|k
    · exact Tower.seeds 0 r s
    · exact resolve_nine r s
    · exact Tower.crossing (actual k).1 r s
    exact Tower.seeds (k+1) r s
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

theorem results (i : Index) : f (y i) = some (b i) ∧ g (b i) = some (y i) :=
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
  | zero => exact results (toLex (.inl 0))
  | succ k => exact results (toLex (.inr k))

theorem nine : f (block 0) = some (R5ZFullPairRank.headB 0 false) ∧
    g (R5ZFullPairRank.headB 0 false) = some (block 0) := results (toLex (.inl 1))

theorem diagonal (k : ℕ) : f (towerY k) = some (R5ZFullPairRank.headB k true) ∧
    g (R5ZFullPairRank.headB k true) = some (towerY k) := results (toLex (.inl (k+2)))

theorem supportY {x : Word} (h : U x) : yFace.q.support x = [] := by
  obtain ⟨i,rfl⟩ := h
  exact (readyY i).2

theorem supportB {x : Forest} (h : V x) : bFace.q.support x = [] := by
  obtain ⟨i,rfl⟩ := h
  exact (readyB i).2

end R5Z.Cantor.Queries.LiftRun.TowerBasis
