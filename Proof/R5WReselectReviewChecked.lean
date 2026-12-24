import R5WReselectReviewJoin
import R5WReselectSendCheck

/-! 固定实际的跨层检查，核对比较程序与验史末项。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WRegister R5WCode R5WHistory R5WReselect
open R5WCrossJoin (query)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {B D : Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}

theorem final_check (X : Request M R D (query D ((R5WReselectSend.check B).and Q)) A₀)
    (i : Num V) : (R5WReselectSend.check B).check R (X.d i) ∧ Q.check R (X.d i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := R5WTapes.project (X.history.finalCheck i)
  exact h

/-- 无需提前固定任意模型，也不需要给出任何外部的序良基性。 -/
theorem checked_endpoint (send : SendProof R5WReselectSend.check) (body : BodyProof) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) :=
  join R5WReselectSend.check send body R5WSiblings.unitCheck
end
end R5WReselectReview
