import R4Prefix
import CoverWindow
import StarSplit

/-! Small regression checks for self-reference, a repeated head and literal truncation. -/
set_option autoImplicit false
namespace R4Prefix.Checks
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open LetterHeight (stars atom physical)

/-- The inner control of `F[0]` points to the containing column. -/
theorem self : Relation.TransGen Raw.Step (wrap (.snoc .nil (bare 2))) (WeakE.Fn 0) := by
  apply strict (shaped (WeakE.Cover.layer_shape 0) _)
  · decide +kernel
  · exact .inside (b:=one) (c:=.nil) (p:=1) (.heads (b:=.nil) (d:=two 2 2)
      (by simp [bare]) ⟨[(2,.nil)],rfl⟩)

/-- Drop a later head without deleting the outer column. -/
theorem repeated : Path (stars 0 1) (stars 0 2) := by
  have g := LetterHeight.stars_generated (D:=1) (i:=0) (k:=2) (by decide) (by decide)
  exact heads (c:=physical 1 [(0,atom 0 ⊤)]) g (by decide +kernel)
    ⟨[(1,LetterHeight.height 1 (atom 0 ⊤))],rfl⟩

/-- The nonempty ordinary step produces two copies. Keep only the first. -/
theorem seam : Relation.TransGen Raw.Step (one.snoc .nil) (limitChild 1) := by
  have g : Generated (one.snoc (bare 1)) := ⟨1,.refl⟩
  exact first_seam (body:=[.nil]) (n:=2) g (by decide +kernel)

#print axioms self
#print axioms repeated
#print axioms seam
end R4Prefix.Checks
