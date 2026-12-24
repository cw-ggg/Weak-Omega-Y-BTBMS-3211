import R4SpliceSearch
import R4Search

/-! Small kernel reductions of `Raw.fs`. Expected columns are given literally,
without referring to the copy, cursor or shift functions. -/
set_option autoImplicit false
namespace R4Splice.Checks
open TBMS.Native TBMSY.BTBMS.NER LetterHeight

private def fin (v : Nat) : Letter := atom 0 (↑v)

/-- Seed dimensions. The only new column is the unchanged shell. -/
theorem empty_one :
    Raw.fs (bare (Expr.ofColumns [.nil]) 1 0 [(0,fin 0)]) 1 =
      some (Expr.ofColumns [.nil,physical 1 [(0,fin 0)]]) := by decide +kernel

/-- Empty donor, span two. Both the internal column and the second shell
move finite label zero, by different offsets on the last block. -/
theorem empty_two :
    Raw.fs (bare (Expr.ofColumns [.nil,physical 1 [(0,fin 0)]]) 2 0
      [(1,fin 0),(0,fin 0)]) 2 = some (Expr.ofColumns [
        .nil, physical 1 [(0,fin 0)],
        physical 2 [(1,fin 0),(0,fin 0)], physical 3 [(2,fin 2)],
        physical 4 [(3,fin 2),(2,fin 2)], physical 5 [(4,fin 4)]]) := by decide +kernel

/-- The query consumes the first donor head. The other survives, retaining
its parent and finite label below the cut even in the second copy. -/
theorem partial_donor :
    Raw.fs (bare (Expr.ofColumns [.nil,physical 1 [(0,⊥),(0,fin 0)]]) 2 1 [(1,⊥)]) 2 =
      some (Expr.ofColumns [.nil,physical 1 [(0,⊥),(0,fin 0)],
        physical 2 [(1,⊥),(0,fin 0)],physical 3 [(2,⊥),(0,fin 0)]]) := by decide +kernel

#print axioms empty_one
#print axioms empty_two
#print axioms partial_donor
end R4Splice.Checks

namespace R4Splice
open WeakE.Cover.Search

/-- Composition check with the terminating search, uniformly in the dimension. -/
theorem makeCut_of_local (D : Nat) (adj : ∀ X, WeakE.Cover.Shape X → LocalA X)
    (write : WriteAt) : WeakE.Cover.MakeCut D :=
  makeCut_of_search (prepare D adj write)

#print axioms makeCut_of_local
end R4Splice
