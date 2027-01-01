import R5ZCantorLiftTowerHead
/-! Both directions of the actual finite recursion at every positive budget. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (forward backward)
open R5ZYLiftPosition (sourceAt block)
open R5ZFullPairRank (Single headB target)
open R5ZStableScanY (line line_ok)
open Heads (Forward Backward)
open R5TriProbe (L)

open Full (Native raw)
open R5ZYLiftPosition (b)

def toOrdinary (n : ℕ) := R5ZOuterFuel.Native.runY yPort bPort n
def toWeak (n : ℕ) := R5ZOuterFuel.Native.runBT yPort bPort n

variable {x d : Word} {y e : Forest}

theorem apply (a : Single x d) (b : Native y e)
    (h : ∀ (r : Forward) (s : Backward),
       R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r d = some e ∧
       R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s e = some d) (n : ℕ) :
    toOrdinary (n+1) x = some y ∧ toWeak (n+1) y = some x := by
  let r := R5ZTipDepth.run yRun bRun (forward yPort bPort) n
  let s := R5ZTipDepth.run bRun yRun (backward bPort yPort) n
  obtain ⟨i,j⟩ := h r s
  have l : yRun.stable d = true := a.stable
  have t := b.stable
  apply raw a b
  · change yRun.step bRun (R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r) r d = some e
    rw [step,if_pos l,i];simp [t]
  change bRun.step yRun (R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s) s e = some d
  rw [step,if_pos t,j];simp [l]

theorem input (k : ℕ) (p : Bool) : Native (target k p) (headB k p) :=
  ⟨R5ZFullPairRank.fixedB k p,R5ZFullPairRank.blocksB k p,R5ZFullPairRank.realB k p,
   R5ZFullPairRank.stableB k p,R5ZFullPairRank.treeB k p,R5ZFullPairRank.supportB k p⟩

theorem diagonal (n k : ℕ) :
    toOrdinary (n+1) (b (k+2)) = some (target k true) ∧
    toWeak (n+1) (target k true) = some (b (k+2)) := by
  obtain ⟨w,e,_⟩ := R5ZFullPairRank.diagonal k
  exact apply e (input k true) (crossing e) n

theorem nine (n : ℕ) : toOrdinary (n+1) [1,3,9] = some (target 0 false) ∧
    toWeak (n+1) (target 0 false) = some [1,3,9] := by
  apply apply (R5ZFullPairRank.single false) (input 0 false) _ n
  intro r s
  have ay : R5ZFullRealY.depth [R5ZFullReadY.tree false] = 2 := by
    rw [R5ZFullRealY.depth,WellFounded.fix_eq];dsimp only [R5ZFullReadY.tree]
    rw [WellFounded.fix_eq];dsimp only [R5ZFullReadY.inner]
    rw [WellFounded.fix_eq]
  have ab : depth [R5ZFullReadY.target false] = 2 := by
    rw [depth,WellFounded.fix_eq];dsimp only [R5ZFullReadY.target]
    rw [WellFounded.fix_eq];dsimp
    rw [WellFounded.fix_eq]
  have i : bPort.read (headB 0 false) = some [R5ZFullReadY.target false] := by rfl
  have j : bPort.write [R5ZFullReadY.target false] = some (headB 0 false) := by
    simp only [bPort,ab];rfl
  have u : yPort.read (block 0) = some [R5ZFullReadY.tree false] := by
    change Full.yPort.read (block false.toNat) = _
    simp only [Full.yPort,Full.firstY,R5ZFullReadY.actual];rfl
  have v : yPort.write [R5ZFullReadY.tree false] = some (block 0) := by
    simp only [yPort,
      R5ZFullRealY.writeY,ay]
    exact R5ZFullWriteY.write_tree false
  change R5ZTipDepth.resolve yRun bRun (forward yPort bPort) r (block 0) = some (headB 0 false) ∧
    R5ZTipDepth.resolve bRun yRun (backward bPort yPort) s (headB 0 false) = some (block 0)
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
end R5Z.Cantor.Queries.LiftRun.Tower
