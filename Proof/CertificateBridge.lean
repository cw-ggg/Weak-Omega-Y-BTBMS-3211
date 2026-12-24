import R4Reverse
import R4ValidityGenerated
import R4Cut

/-! Cofinality at F is unconditional. Equality still requires the certificates
and a well-order on the generated closed segment through E. -/
set_option autoImplicit false
namespace CertificateBridge
open WeakE

theorem cofinal : R4Reverse.Cofinal := by
  intro x hx
  obtain ⟨n, z, hz, h, _⟩ := R4Validity.cofinal_raw x.property.1 generatedF hx
  rw [expandF] at hz
  cases Option.some.inj hz
  exact ⟨n, h.imp_right (fun e => Subtype.ext e)⟩

theorem equality [IsWellOrder Segment prior]
    (cover : ∀ n, Nonempty (R4Reverse.Certificate n)) : rank stack = OmegaY.PTO.omegaType :=
  R4Reverse.equality cover cofinal (fun D _ => ⟨R4Cut.simulation D⟩)

#check cofinal
#check equality
#print axioms cofinal
#print axioms equality
end CertificateBridge
