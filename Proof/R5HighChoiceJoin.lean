import R5HighChoice
import R5HighActive
import R5HighLevels
import R5HighUpGuard
import R5HighUpCut

/-! 合入具体成员、键比较和优先级。由首切单独推出实选位，再解释后切。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
namespace R5HighChoice
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open R5HighAux.Old R5WDescent R5HighUp R5HighEvents R5HighRoot
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z}

def full (cost : Active.Registry K n) (point : Tables K (n+6)) : Programs K n :=
  let act := Active.stages (Active.register cost)
  programs act (R5HighActive.member act point) (R5HighLevels.less point) (guards K n)

variable (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B)
  {cost : Active.Registry K n} {point : Tables K (n+6)}
/-- 在取得活动价格行或后切游标之前，首游标本身已足以读出实选位。 -/
theorem full_selected (h : Normal (B:=B) e) (sol : Solves (full cost point).plan.bodies.tables z (T z))
    (hp : ∀ x j, (point 0).eval (Syntax.empty K B)
      (Hist.cons (num B j) (Hist.cons x (R5HighBody.base (bottom K B) z))) ↔ e.X.cut x = j) :
    ∀ x, T z 0 (bottom K B) (R5HighBody.chosen B x) ↔ (e.X.slice e.key).selected x := by
  let act := Active.stages (Active.register cost)
  exact selected (active:=act) (m:=R5HighActive.member act point)
    (l:=R5HighLevels.less point) (short:=guards K n) (T:=T z) h sol
    (fun a x => R5HighActive.stock_eval e _ a x)
    (fun _ x y => R5HighLevels.row_eval e hp _ x y)


theorem full_readsAt {cut : (f.book T).grid.E → Obj B → Num B.V}
    (h : Normal (B:=B) e) (sol : Solves (full cost point).plan.bodies.tables z (T z))
    (read : Active.Reads (f.book T) cost z)
    (ok : f.Correct T cut) (cur : PointAt point (f.book T).history z cut) :
    (full cost point).Reads (f.book T).history z e.X.inputs (f.fibres T cut) := by
  have hl : Less (R5HighLevels.less point) (f.book T).history z (f.fibres T cut) :=
    R5HighLevels.lessAt e cut cur (fun _ _ => rfl)
  let act := Active.stages (Active.register cost)
  have sel := selected (active:=act) (m:=R5HighActive.member act point)
    (l:=R5HighLevels.less point) (short:=guards K n) (T:=T z) h sol
    (fun a x => R5HighActive.stock_eval e _ a x) (by
      intro a x y
      rw [← Syntax.mask (T z),← ok.raw]
      exact hl (f.book T).grid.first a x y)
  have hm := R5HighActive.member_on f T act (point:=point)
    (fun u _ x m j => (cur u x j).trans (by rw [ok.atMember u x m])) (Active.onStage _ _ read) sel
  refine readsAt act (guards K n) h ?_ hl
  intro u i t a x
  exact (hm u a x).trans (and_congr_right fun m => by rw [ok.name m])

theorem full_reads (h : Normal (B:=B) e) (sol : Solves (full cost point).plan.bodies.tables z (T z))
    (read : Active.Reads (f.book T) cost z)
    (cur : Point point (f.book T).history z (f.book T).physical.L) :
    (full cost point).Reads (f.book T).history z e.X.inputs (f.book T).Y :=
  full_readsAt f T (cut:=(f.book T).physical.L.point) h sol read ⟨fun _ => rfl, fun _ _ _ => rfl⟩ cur

theorem finish (h : Normal (B:=B) e) (b : Ready B) (chk : Checks B (K+1) n)
    (st : Stored B T) (sol : Solves (full cost point).plan.bodies.tables z (T z))
    (read : Active.Reads (f.book T) cost z)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (cur : Point point (f.book T).history z (f.book T).physical.L)
    (body : f.Readback T) : e.opening.Continues (n+1) K :=
  f.finish T b chk st sol (full_reads f T h sol read cur) rfl rfl read reg cur body

open OmegaY.PTO

/-- 剩余条件全在同一规范入口和同一价格数据上。 -/
theorem bound (cost : Active.Registry K n) (point : Tables K (n+6))
    (data : ∀ x : R5HighPay.Case (full cost point).plan.bodies.tables, letI := numOrder x.B.H
      ∀ [Zero (Num x.B.V)] (e : Entry x.B.H K n x.z), Normal (B:=x.B) e →
      ∃ f : Fees (B:=x.B) e, let b := f.book x.rows
        Active.Reads b cost x.z ∧ (∀ y, b.middle y → f.tar.ready f.ranks y) ∧
        Point point b.history x.z b.physical.L ∧ f.Readback x.rows) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) := by
  apply fromCuts (full cost point).plan.bodies.tables
  intro x
  letI := numOrder x.B.H
  intro _ e h
  obtain ⟨f,read,reg,cur,body⟩ := data x e h
  exact finish f x.rows h x.ready x.checks x.storage (x.equations x.z) read reg cur body

end
end R5HighChoice
