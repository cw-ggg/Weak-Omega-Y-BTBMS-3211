import R5HighUpRows

/-! 同一事件的单名成员和键比较。标签一律以其次序数作参数。 -/
set_option autoImplicit false
namespace R5HighChoice
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open R5HighUp R5HighEvents R5WChoose R5WDescent
open R5HighAux.Old (Tables earlier)
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {L S : Type} [LinearOrder L]
local infixr:67 " ::: " => Hist.cons

def Member (m : Tables K (n+6)) (A : History G) (z : Obj B) (F : G.E → Fibre B.H L S) :=
  ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
    ∀ (a : Label B.H) x, (m i).eval (earlier A.table i t)
      (x ::: Selection.label B a ::: R5HighBody.base t z) ↔ (F u).member x ∧ (F u).name x = a

def Less (l : Tables K (n+6)) (A : History G) (z : Obj B) (F : G.E → Fibre B.H L S) :=
  ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
    ∀ (a : Label B.H) x y, (l i).eval (earlier A.table i t)
      (x ::: y ::: Selection.label B a ::: R5HighBody.base t z) ↔ (F u).key x < (F u).key y

end
end R5HighChoice
