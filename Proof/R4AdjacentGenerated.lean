import R4AdjacentArchive
import R4ValidityGenerated
import R4Search

/-! Generated ordinary expressions satisfy the physical adjacency law.
    No well-order or cardinal premise enters the preparation theorem. -/
set_option autoImplicit false
namespace R4Adjacent
open TBMS.Native TBMSY.BTBMS.NER.Raw
open WeakE.Cover (Shape)
open WeakE.Cover.Search (LocalA CanPrepare WriteAt)

theorem generated {x : Expr} (g : Generated x) : Adjacent x := by
  obtain ⟨_,std,rfl⟩ := (R4Validity.generated_iff x).mp g
  exact Archive.adjacent_of_std std

theorem graph_conditionA {X : WeakE.Segment} (sh : Shape X) :
    ThresholdRoute.ConditionA (graph X) := conditionA sh (generated X.property.1)

theorem search_generated : ∀ X : WeakE.Segment, Shape X → LocalA X :=
  Archive.search_of_generated_iff R4Validity.generated_iff

theorem prepare (D : Nat) (write : WriteAt) : CanPrepare D :=
  WeakE.Cover.Search.prepare D search_generated write

end R4Adjacent
#print axioms R4Adjacent.generated
#print axioms R4Adjacent.graph_conditionA
#print axioms R4Adjacent.search_generated
#print axioms R4Adjacent.prepare
