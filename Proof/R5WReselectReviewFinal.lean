import R5WReselectReviewBody
import R5WReselectSend

/-! 无提取弱岩浆 ω-Y 的整个生成序与原版普通 BTBMS 标准域中 3211 的严格初段。 -/
set_option autoImplicit false
namespace R5WReselectReview
open OmegaY.PTO

theorem final :
    ∃ w : IsWellOrder Cut below, omegaType = rho3211 w ∧ Nonempty (Before ≃r below) :=
  send_endpoint R5WReselect.Paid.sendProof

theorem wellOrder : IsWellOrder Cut below := final.choose

theorem equality : omegaType = rho3211 wellOrder := final.choose_spec.1

theorem iso : Nonempty (Before ≃r below) := final.choose_spec.2

theorem original :
    ∃ w : IsWellOrder _ (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack))),
      OmegaY.PTO.omegaType = @Ordinal.type _ _ w := ⟨wellOrder,equality⟩

#check final
#check original
#print axioms final
#print axioms wellOrder
#print axioms equality
#print axioms iso
#print axioms original
end R5WReselectReview
