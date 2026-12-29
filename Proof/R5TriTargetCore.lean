import YNext.TreeSentinel
import IBLPShift.Seeds
import IBLPShift.Ranks

/-! Local diagram obligations for the finite-tree simulation. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift YNext.TreeBook
open OmegaY (Row)

/-- The only strict payment is made by the terminal proper truncation. -/
structure Local (K : ℕ) (C : Frame → Diagram → Prop) (T : Frame → Diagram → ℕ → Prop) : Prop where
  load : ∀ ⦃F X⦄, IBLP.Path D X → C F X → ∀ m, 2 ≤ m →
    ∃ Y, IBLP.Path X Y ∧ T F Y m
  push : ∀ ⦃F X m c a l⦄, IBLP.Path D X → Push F K c a l → 1 ≤ m → T F X (m+1) →
    ∃ Y, IBLP.Path X Y ∧ T (extend F c a l) Y m
  splice : ∀ ⦃F H X m c u⦄ ⦃b : Row⦄, IBLP.Path D X → Align F H K c u b b →
    1 ≤ m → T F X (m+1) → ∃ Y, IBLP.Path X Y ∧ T (paste F H c u b) Y m
  close : ∀ ⦃H X n⦄, IBLP.Path D X → Strict H K → 0 < n → n < H.width → T H X 2 →
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ C (shorten H n) Y

/-- One complete round, including any preparatory horizontal insertions. -/
def Closure (K : ℕ) (C : Frame → Diagram → Prop) :=
  ∀ ⦃F G X⦄, IBLP.Path D X → C F X → Down K G F →
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ C G Y

/-- A non-strict path suffices for the global comparison when r = 0. -/
def Root (K r : ℕ) (C : Frame → Diagram → Prop) :=
  ∃ X, IBLP.Path (op (F K) (2*r+8)) X ∧ C (initial K r) X

/-- Two genuine steps pay for the successor and the strict inequality of §10. -/
def Start (K : ℕ) (C : Frame → Diagram → Prop) :=
  ∀ r, ∃ Z X, Descent Z (op (F K) (2*r+8)) ∧ Descent X Z ∧ C (initial K r) X

end R5TriTarget
