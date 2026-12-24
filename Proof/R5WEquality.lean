import R5WReselectSend
import R5WReselectReviewBody

/-! 无提取弱岩浆 ω-Y 全序与普通 BTBMS 标准域中 3211 以下的严格初段。 -/
set_option autoImplicit false
namespace R5WEquality
open OmegaY.PTO R5WReselectReview

/-- 直接在原版标准域上陈述良序、序型等式和关系同构。 -/
theorem endpoint :
    ∃ w : IsWellOrder {x : BTBMS.Std // BTBMS.Std.lt x (R4Validity.read WeakE.stack)}
        (Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack))),
      OmegaY.PTO.omegaType = @Ordinal.type _ _ w ∧
      Nonempty (OmegaY.PTO.Before ≃r
        Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (R4Validity.read WeakE.stack))) :=
  R5WReselectReview.send_endpoint R5WReselect.Paid.sendProof

theorem wellOrder : IsWellOrder Cut below := endpoint.choose

theorem equality : omegaType = rho3211 wellOrder := endpoint.choose_spec.1

noncomputable def iso : Before ≃r below := Classical.choice endpoint.choose_spec.2

theorem expand3211 : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1) = some (R4Validity.read WeakE.stack).val := path3211

#check @endpoint
#check @wellOrder
#check @equality
#check @iso
#check @expand3211
#print axioms endpoint
#print axioms wellOrder
#print axioms equality
#print axioms iso
#print axioms expand3211
end R5WEquality
