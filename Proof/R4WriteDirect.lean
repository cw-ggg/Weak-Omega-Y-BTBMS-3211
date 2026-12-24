import R4WriteAt
import R4LowerDirect

/-! Direct unconditional writer. Only the outer head cut is needed beyond
`R4Lower.direct_shape`. There is no archive dependency. -/
set_option autoImplicit false
namespace WeakE.Cover.Write
open TBMS.Native WordPrice

theorem split_direct (b : Expr) (p : Nat) : SplitAt b p := by
  intro P a d k h ok lt hk
  obtain ⟨X,e,shape⟩ := h.segment
  have eq := e
  rw [source,LetterBridge.height_eq] at eq
  rw [put_replicate,LetterBridge.height_eq,← e]
  exact R4Lower.direct_shape shape rfl eq h.valid ok lt hk

theorem write_direct {b : Expr} {p : Nat} {P : Column} {a : Letter} {v : List Letter}
    (h : Active b p P a) (ne : v ≠ []) (desc : Desc v)
    (ok : ∀ z ∈ v, Valid b.columns.length z) (small : ∀ z ∈ v, z < a) :
    Written b p P a v := write (split_direct b p) h ne desc ok small

theorem writeAt_direct : Search.WriteAt :=
  writeAt (fun g nc pre => R4Prefix.heads g nc pre) split_direct

#print axioms split_direct
#print axioms write_direct
#print axioms writeAt_direct
end WeakE.Cover.Write
