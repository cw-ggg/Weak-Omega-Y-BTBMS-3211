import R5ZCantorLiftFullAtom
/-! Both directions of the actual finite recursion at every positive budget. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun.Full
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (forward backward)
open R5ZYLiftPosition (sourceAt block)
open R5ZFullPairRank (Single headB target)
open R5ZStableScanY (line line_ok)
open Heads (Forward Backward)
open R5TriProbe (L)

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

theorem pair (n : ℕ) (p : Bool) :
    toOrdinary (n+1) (sourceAt p.toNat) = some (target 0 p) ∧
    toWeak (n+1) (target 0 p) = some (sourceAt p.toNat) :=
  apply (R5ZFullPairRank.single p) (input 0 p) (crossing p) n

theorem both (n : ℕ) :
    (toOrdinary (n+1) [1,3,9] = some (target 0 false) ∧
      toWeak (n+1) (target 0 false) = some [1,3,9]) ∧
    (toOrdinary (n+1) [1,3,10] = some (target 0 true) ∧
      toWeak (n+1) (target 0 true) = some [1,3,10]) :=
  ⟨pair n false,pair n true⟩

theorem seed (n k : ℕ) :
    toOrdinary (n+1) [1,k+3] = some (L k) ∧ toWeak (n+1) (L k) = some [1,k+3] ∧
    R5Translator.EqualRank [1,k+3] (L k) := by
  have u : Single [1,k+3] (line k) := ⟨R5ZStableSeeds.fixedY k,R5ZStableSeeds.blocksY k,
    (line_ok k).1,(line_ok k).2,R5ZStableSeeds.supportY k⟩
  have v : Native (L k) (R5ZStableSeeds.headB k) :=
    ⟨R5ZStableSeeds.fixedB k,R5ZStableSeeds.blocksB k,R5ZStableSeeds.realB k,
      R5ZStableSeeds.stableB k,R5ZStableSeeds.treeB k,R5ZStableSeeds.supportB k⟩
  exact ⟨(apply u v (seeds k) n).1,(apply u v (seeds k) n).2,R5Z.Scale.seed k⟩
end R5Z.Cantor.Queries.LiftRun.Full
