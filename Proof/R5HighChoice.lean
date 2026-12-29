import R5HighChoicePriority

/-! 同步程序在任意实切、任意标签上读出逐名贪心的三项测试。
首行可单独读取，故后切的成员式可使用首行实选位。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighChoice
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second
open R5HighAux.Old R5WDescent R5HighUp R5HighEvents R5HighRoot R5HighBody
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {z : Obj B} {J : Oracle K r B} {v : Env B}
  {L S : Type} [LinearOrder L] {F : Fibre B.H L S}
local infixr:67 " ::: " => Hist.cons
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z}

def programs (active m l short : Tables K (n+6)) : Programs K n :=
  ⟨active,fun i => ⟨m i,l i,priority⟩,short⟩

theorem uniform {m l : Code K r} (h : Normal (B:=B) e)
    (hm : ∀ a x, m.eval J (x ::: Selection.label B a ::: v) ↔ F.member x ∧ F.name x = a)
    (hl : ∀ a x y, l.eval J (x ::: y ::: Selection.label B a ::: v) ↔ F.key x < F.key y) :
    Selection.Uniform ⟨m,l,priority⟩ J v e.X.inputs F :=
  fun a => ⟨hm a,hl a,priority_eval h⟩

theorem readsAt {G : Grid K n B} {A : History G} {Y : G.E → Fibre B.H L S}
    (active short : Tables K (n+6)) {m l : Tables K (n+6)} (h : Normal (B:=B) e)
    (hm : Member m A z Y) (hl : Less l A z Y) :
    (programs active m l short).Reads A z e.X.inputs Y :=
  fun u => uniform h (hm u) (hl u)

theorem reads (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B)
    (active short : Tables K (n+6)) {m l : Tables K (n+6)} (h : Normal (B:=B) e)
    (hm : Member m (f.book T).history z (f.book T).Y)
    (hl : Less l (f.book T).history z (f.book T).Y) :
    (programs active m l short).Reads (f.book T).history z e.X.inputs (f.book T).Y :=
  readsAt active short h hm hl

theorem selected {active m l short : Tables K (n+6)} {T : Oracle K (n+6) B}
    (h : Normal (B:=B) e) (sol : Solves (programs active m l short).plan.bodies.tables z T)
    (hm : ∀ a x, (m 0).eval (Syntax.empty K B)
      (x ::: Selection.label B a ::: R5HighBody.base (bottom K B) z) ↔
        (e.X.raw e.key).member x ∧ (e.X.raw e.key).name x = a)
    (hl : ∀ a x y, (l 0).eval (Syntax.empty K B)
      (x ::: y ::: Selection.label B a ::: R5HighBody.base (bottom K B) z) ↔
        (e.X.raw e.key).key x < (e.X.raw e.key).key y) :
    ∀ x, T 0 (bottom K B) (chosen B x) ↔ (e.X.slice e.key).selected x := by
  let p := programs active m l short
  have u : Selection.Uniform (p.search 0) (Syntax.empty K B) (R5HighBody.base (bottom K B) z)
      e.X.inputs (e.X.raw e.key) := uniform h hm hl
  have q : (Selection.positive (p.search 0)).Agrees e.X e.key z := fun a => Selection.positive_eval u a
  have r : p.plan.bodies.start = (Selection.positive (p.search 0)).start := rfl
  exact R5HighRoot.members e.X e.key _ r sol q.hits

end
end R5HighChoice
