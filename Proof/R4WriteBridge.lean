import R4WriteAt
import R4LowerShape
import R4PrefixCap

/-! Combine the independent physical lowering, truncation and search contracts. -/
set_option autoImplicit false
namespace WeakE.Cover.Write
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

/-- A restriction of `Cap` to the exact frame at each active head. -/
def ActiveCap : Prop := ∀ {b p P a}, Active b p P a →
  R4Lower.Cap ⟨b,P,p+1⟩ (source b p P a)

theorem split_of_cap (cap : ActiveCap) (b : Expr) (p : Nat) : SplitAt b p := by
  intro P a d k h ok lt hk
  obtain ⟨X,e,shape⟩ := h.segment
  have c : R4Lower.Cap ⟨b,P,p+1⟩ (source b p P a) := cap h
  rw [← e] at c
  have eq := e
  rw [source,LetterBridge.height_eq] at eq
  rw [put_replicate,LetterBridge.height_eq,← e]
  exact R4Lower.split_shape shape rfl eq c h.valid ok lt hk

theorem writeAt_of_cap (cap : ActiveCap) : Search.WriteAt :=
  writeAt (fun g nc pre => R4Prefix.heads g nc pre) (split_of_cap cap)

theorem writeAt_of_one (one : R4Prefix.OneExists) : Search.WriteAt := by
  apply writeAt_of_cap
  intro b p P a h
  obtain ⟨X,e,_⟩ := h.segment
  rw [← e]
  exact R4Prefix.cap one X.property.1 _

#print axioms split_of_cap
#print axioms writeAt_of_cap
#print axioms writeAt_of_one
end WeakE.Cover.Write
