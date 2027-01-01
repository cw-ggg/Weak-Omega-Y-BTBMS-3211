import R5ZTipDescentPrefix
import R5ZTipDescentFresh
import R5ZTipDescentReads

namespace R5ZTipDescent
open R5ZTipDepth R5ZTipStruct R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 2000000

/-- 原号 c 与压紧输入 d 的请求表不能混用。 -/
def AtDense {X Z : Type} [LinearOrder X] (A : LiftRun X) (F : Face X) (P : Machine X Z)
    (c : X) := ∃ d, F.dense c = some d ∧ F.Fin d ∧ d ≤ c ∧ A.stable d = true ∧
    ∀ u ∈ returns A P d, ∃ z, F.dense u = some z ∧ F.Fin z ∧ z ≤ u ∧ u < d

theorem denseY {P : Machine Word Forest} (a : Initial yRun yFace P)
    {c : Word} (v : yFace.Fin c) (t : yRun.stable c = true) : AtDense yRun yFace P c := by
  obtain ⟨_,_,d,e,_,_,s,_⟩ := R5ZRaiseSelfY.stable_run v.1 t
  obtain ⟨_,j,r,l⟩ := dense Heads.weak_model wellY v
  obtain rfl := Option.some.inj (j.symm.trans e)
  exact ⟨_,j,r,l,s,fun _ m => descent weak crownY liftY Heads.weak_model wellY r s (a _ r s) m⟩

theorem denseB {P : Machine Forest Word} (a : Initial bRun bFace P)
    {c : Forest} (v : bFace.Fin c) (t : bRun.stable c = true) : AtDense bRun bFace P c := by
  obtain ⟨d,e,_,_,s,_⟩ := R5ZStableBT.stable_run v.1 (R5ZStableBT.stable_iff.mp t)
  have p : bFace.dense c = some d := by
    have i : bFace.q.support c = R5ZBTZone.atoms c := R5ZZoneBTRun.support_exact c
    rw [Face.dense,shrink,i];exact (R5ZRenameBT.lowered v.1.1 e).run
  obtain ⟨_,j,r,l⟩ := dense Heads.ordinary_model wellB v
  obtain rfl := Option.some.inj (j.symm.trans p)
  have st := R5ZStableBT.stable_iff.mpr s
  exact ⟨_,j,r,l,st,fun _ m => descent ordinary crownB liftB Heads.ordinary_model wellB r st (a _ r st) m⟩
end R5ZTipDescent
