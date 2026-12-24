import R4AdjacentFirst
import R4SearchGreedy

/-! Public input to the preparation search. Only the initial shaped expression
    needs the response property. -/
set_option autoImplicit false
namespace R4Adjacent
open WeakE.Cover WeakE.Cover.Search

/-- The search predicate is exactly the adjacent-chain predicate on the
    concrete threshold graph. Its paths need not be raw responses. -/
theorem local_iff_conditionA {X : WeakE.Segment} (sh : Shape X) :
    LocalA X ↔ ThresholdRoute.ConditionA (graph X) := by
  refine ⟨?_,local_of_graph sh⟩
  intro h u
  rcases locate_row X u with he | ⟨r,e⟩
  · change (marks (row X u)).IsChain _
    rw [he]; exact .nil
  rw [graph_row r e, List.isChain_iff_getElem]
  intro i hi
  have hi' : i+1 < (row X u).length := by simpa using hi
  rw [get_marks,get_marks]
  refine ⟨(boundary_step _ hi').le,?_⟩
  have tail := h u _ r e i hi'
  suffices ∀ {a b}, Tail X (boundary (row X u) i) a b →
      ThresholdRoute.Path (graph X) (boundary (row X u) i) a b from this tail
  intro a b path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .nil _
  | head edge _ ih =>
    obtain ⟨m,mem,hp,ok⟩ := (head_iff_mark sh).mp edge
    exact .cons mem ok (hp.symm ▸ ih)

theorem search_local {X : WeakE.Segment} (sh : Shape X) (ha : Adjacent X.val) : LocalA X :=
  localA sh ha

theorem search (ha : ∀ X : WeakE.Segment, Shape X → Adjacent X.val) :
    ∀ X : WeakE.Segment, Shape X → LocalA X := fun X sh => search_local sh (ha X sh)

end R4Adjacent
#print axioms R4Adjacent.local_iff_conditionA
#print axioms R4Adjacent.search
