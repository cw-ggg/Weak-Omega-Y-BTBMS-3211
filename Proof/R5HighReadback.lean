import R5HighUpGrid
import R5HighReadbackMake

/-! 同一请求的首切原池与末切全长键足以读回签发图中的每一母项。 -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 11000
namespace R5HighUp.Fees
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second HeadClock
open R5WDescent
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Oracle)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z}

/-- 母项由同一签发图给定。首切实选供旧名支付，末切实长供身体比较。 -/
theorem readback (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B) : f.Readback T := by
  letI := numBot (H:=B.H) e.X.h
  intro selected a g _ pos issue dom rows
  obtain ⟨cert,_,_,_⟩ := R5WReselectReview.extended (R5WEqualityAudit.checks (K+1))
  refine R5HighReadback.make e.X e.key pos (q:=g) ?_ issue dom e.complete e.reads e.scale
    e.value cert e.book ((f.book T).Y (f.book T).grid.last) ?_ selected
  · rintro x ⟨i,h⟩
    exact (rows i x h).2.2
  rintro x ⟨i,h⟩
  exact congrArg (e.key.value x) ((rows i x h).1.trans (congrFun f.len x))

end
end R5HighUp.Fees
