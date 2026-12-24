import R4WriteBridge
import R4WriteSeed
import R4ValidityGenerated

/-! Optional connection to the locked BTBMS archive. -/
set_option autoImplicit false
namespace WeakE.Cover.Write.Archive
open TBMS.Native

theorem activeCap : ActiveCap := by
  intro b p P a h
  obtain ⟨X,e,_⟩ := h.segment
  rw [← e]
  exact R4Prefix.cap R4Validity.oneExists X.property.1 _

theorem splitAt (b : Expr) (p : Nat) : SplitAt b p := split_of_cap activeCap b p

theorem writeAt : Search.WriteAt := writeAt_of_one R4Validity.oneExists

theorem controlled_seed (D : Nat) :
    Path (TBMS.Native.one.snoc ((seedRow (code (cap D))).snoc 1 .nil)) (Fn D) :=
  (Seed.write_seed (splitAt _ _) D).2

#print axioms controlled_seed
#print axioms activeCap
#print axioms splitAt
#print axioms writeAt
end WeakE.Cover.Write.Archive
