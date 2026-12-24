import R5WReselectReviewChecked
import R5WReselectBody

/-! 接入末切身体的独立构造。只保留发送者条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WCode R5WHistory R5WReselect R5KProgram R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical

theorem actual_body : BodyProof := by
  intro n D Q U V M _ R X d
  letI := numOrder M.toHeadData
  exact Paid.body X d

theorem safe_iff_send {n : ℕ} {D : Decoder n} {Q : Extra n} {E : BitTest (good n)}
    (c : Certified D E) (l : D.Linear) (v : R5WCrossJoin.verify D Q) :
    D.SafeWords (n+1) ↔ SendAt D Q := by
  rw [safe_iff_local c l v, local_iff_parts]
  apply and_iff_left_of_imp
  intro _ U V M _ R X
  letI := numOrder M.toHeadData
  exact Paid.pricedBody X

theorem send_endpoint (send : SendProof R5WReselectSend.check) :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) :=
  checked_endpoint send actual_body
end R5WReselectReview
