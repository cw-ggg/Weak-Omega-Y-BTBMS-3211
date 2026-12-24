import R4PrefixHeads
import R4LowerPath

/-! Bridge to the independent lowering argument. No lower module imports this bridge. -/
set_option autoImplicit false
namespace R4Prefix
open TBMS.Native TBMSY.BTBMS.NER.Raw R4Lower
variable {x y src : Expr} {f : Frame}

theorem fragment (a : Fragment y x) : AtomPrefix y x := by
  induction a with
  | empty => exact .columns List.nil_prefix
  | @slot b x h g p P c cs es outer inner _ ih =>
    exact .trans (.inside ih) (.trans
      (.heads (b:=b) (d:=c) (by simp) ⟨es,by rw [inner,Column.entries]; simp⟩)
      (.columns ⟨cs,by rw [outer,Expr.columns]; simp⟩))

theorem cap (one : OneExists) (g : Generated src) (f : Frame) : Cap f src := by
  intro x y hx hy
  exact (AtomPrefix.inside (b:=f.b) (c:=f.P) (p:=f.p) (fragment hy)).path one (generated g hx)

#print axioms fragment
#print axioms cap
end R4Prefix
