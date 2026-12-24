import R4PrefixCap
import R4ValidityGenerated

/-! The archive supplies totality. Ordinary prefix modules remain archive-independent. -/
set_option autoImplicit false
namespace R4Prefix.Archive
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {x y src : Expr}

theorem atom (g : Generated x) (a : AtomPrefix y x) : Path y x :=
  a.path R4Validity.oneExists g

theorem cap (g : Generated src) (f : R4Lower.Frame) : R4Lower.Cap f src :=
  R4Prefix.cap R4Validity.oneExists g f

private theorem lt_of_path (g : Generated x) (a : Path y x) : ExprLt y x ∨ y = x := by
  induction a with
  | refl => exact .inr rfl
  | tail h step ih =>
    have gy := generated g (.single step)
    obtain ⟨ne,_,eq⟩ := step
    have lt := R4Validity.fs_lt g ne eq
    rcases ih gy with u|u
    · exact .inl (_root_.trans u lt)
    · exact .inl (u.symm ▸ lt)

/-- A nonempty literal address and a strict comparison at every proper atom prefix. -/
theorem proper (g : Generated x) (a : AtomPrefix y x) (ne : y ≠ x) :
    Generated y ∧ ExprLt y x ∧ ∃ ns : List Nat, ns ≠ [] ∧ Raw.walk x ns = some y := by
  have h := atom g a
  obtain ⟨ns,e⟩ := path_walk h
  refine ⟨generated g h,(lt_of_path g h).resolve_right ne,ns,?_,e⟩
  rintro rfl
  exact ne (Option.some.inj e).symm

#print axioms atom
#print axioms cap
#print axioms proper
end R4Prefix.Archive
