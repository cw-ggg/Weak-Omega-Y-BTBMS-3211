import R4LowerDirect
import CoverWindow

/-! Representative literal paths,
checked by kernel reduction independently of the existential construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace R4Lower.Checks
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight

def zero := atom 0 (↑(0 : Nat))

def twice := one.snoc (physical 1 [(0,zero),(0,zero)])

/-- Single self-referential head, zero stack, two copies of the finite zero. -/
theorem empty_zero :
    walk (WeakE.Fn 0) [2,1,0,0,2,2,0,0,1,1,0,0,1] = some twice := by decide +kernel

/-- Nonempty prefix, sentinel already zero, one bare head as final shell. -/
theorem to_bottom : walk twice [2,0,0,0,1,2] =
    some (one.snoc (physical 1 [(0,zero),(0,⊥),(0,⊥)])) := by decide +kernel

/-- Same self-reference but now the donor's first head is in the prefix. -/
theorem nonempty_zero : walk (stars 0 2) [2,0,1,0,1,1,0,0,2,2,0,0,1,0,1,1,0,0,1] =
    some (one.snoc (physical 1 [(0,atom 0 ⊤),(0,zero)])) := by decide +kernel

/-- The sentinel for the finite one descends through an earlier donor. -/
theorem earlier : walk ((WeakE.Fn 0).snoc (physical 2 [(1,atom 0 ⊤)]))
    [2,1,0,0,0,1,0,0,0,0,2,1,0,0,2,0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0] =
    some ((WeakE.Fn 0).snoc (physical 2 [(1,atom 0 (↑(1 : Nat)))])) := by decide +kernel

/-- The general theorem applies at every layer and every positive multiplicity. -/
theorem finite_layer (D k : Nat) (hk : 0 < k) :
    Relation.TransGen Raw.Step
      (one.snoc (TBMS.Floor.refine .nil 1 (List.replicate k (height 1 (atom D (↑(0 : Nat)))))))
      (WeakE.Fn D) := by
  have eq : (WeakE.layer D).val = one.snoc (Column.snoc .nil 1 (height 1 (atom D ⊤))) :=
    Fn_eq D
  exact direct_shape (p:=0) (WeakE.Cover.layer_shape D) rfl eq
    (by simp) (by simp) (atom_lt.mpr (.inr ⟨rfl,WithTop.coe_lt_top _⟩)) hk

#print axioms empty_zero
#print axioms to_bottom
#print axioms nonempty_zero
#print axioms earlier
#print axioms finite_layer
end R4Lower.Checks
