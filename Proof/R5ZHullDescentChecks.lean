import R5ZHullDescent
import R5ZTipDescentChecks
import R5ZStableSeeds

namespace R5ZHullDescent.Checks
open R5Z.Cantor.Queries R5ZHeadWF R5ZTipDepth
open LiftRun (yRun bRun)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZTipDescent.Gap
set_option maxRecDepth 22000
set_option maxHeartbeats 3800000

/-- 实际返回表中的 u 越过 hc。它由 uc 合法换名而来，仍在以 hc 为界的稳定域。 -/
theorem gap (q : Port Forest) :
    yFace.Fin hc ∧ yRun.stable hc = true ∧ yFace.dense hc = some hc ∧
    u ∈ returns yRun (forward port q) h ∧ uc < hc ∧ hc < u ∧
    yFace.rename (R5ZTipDescent.change yFace (R5ZTipDescent.reserve 0 Nat.succ)) uc = some u ∧
    yRun.Hull yFace (U yRun yFace hc) u ∧ ¬ yRun.Hull yFace (U yRun yFace hc) hc := by
  obtain ⟨_,p,v,t,e⟩ := weak.canonical finite.1 stable.1
  obtain rfl := Option.some.inj (p.symm.trans order.1)
  refine ⟨v,t,e,?_,order.2.2.1,order.2.2.2.1,next_slot.1,?_,?_⟩
  · rw [(actual q).2]; exact List.mem_cons_self
  · exact weak.hull_dense v t finite.2 ⟨_,order.2.1,order.2.2.1⟩
  rw [Native.stable_iff t]
  simp [Below,e]

open R5ZStableScanY (sample small_head)

theorem physical (q : Port Forest) :
    inner (forward scanPort q) sample = [[4]] ∧
    yRun.Layer yFace (U yRun yFace sample) 1 [4] ∧
    returns yRun (forward scanPort q) sample = [] := by
  obtain ⟨_,m,v,t⟩ := R5ZTipDescent.Gap.physical q
  have l : yRun.Level yFace 1 [4] := by
    refine LiftRun.level_succ.mpr ⟨small_head,.inr ⟨_,_,LiftRun.up_min,?_⟩⟩
    simp [LiftRun.Calls]
  refine ⟨m,weak.layer v t l (weak.below small_head (by decide +kernel)),?_⟩
  rw [returns,m,List.flatMap_singleton,frontier]
  rfl

open R5ZStableSeeds (headB)

theorem seed (k : ℕ) (x : Forest) (v : bFace.Fin x) (l : x < headB k) :
    bRun.Hull bFace (U bRun bFace (headB k)) x ∧
    ¬ bRun.Hull bFace (U bRun bFace (headB k)) (headB k) := by
  obtain ⟨_,r,_,s,_,_,_,p,_⟩ := R5ZStableSeeds.entry k (fun _ => none) (fun _ => none)
  refine ⟨ordinary.hull r s v l,?_⟩
  rw [Native.stable_iff (show bRun.stable (headB k) = true from s)]
  simp [Below,p]
end R5ZHullDescent.Checks
