import R5HighUpPulse
import R5HighReadback
import R5HighChoiceJoin

/-! 在同一真实表解上得到选择图、极限图、物理读回和支付执行。 -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 13000
namespace R5HighUp.Fees
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose R5HighEvents R5HighPay
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle Stored Solves)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) {cut : (f.book T).grid.E → Obj B → Num B.V}
    {p : Programs K n} {cost : Active.Registry K n} {point : Tables K (n+6)}

theorem finishAt (b : Ready B) (chk : Checks B (K+1) n) (st : Stored B T)
    (sol : Solves p.plan.bodies.tables z (T z))
    (h : p.Reads (f.book T).history z e.X.inputs (f.fibres T cut))
    (s : p.short = guards K n) (act : p.active = Active.stages (Active.register cost))
    (read : Active.Reads (f.book T) cost z)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (ok : f.Correct T cut) (cur : PointAt point (f.book T).history z cut) :
    e.opening.Continues (n+1) K := by
  letI := numBot (H:=B.H) e.X.h
  let a := f.book T
  let Y := f.fibres T cut
  have m := ok.matchesPlan sol h (by rw [act]; exact Active.onStage _ _ read)
  have g : a.Graph := a.graph_of_reads read st rfl
  let D : a.grid.Detectable := g.detectable
  have data := Correct.data m st D (cur.calculate st rfl D)
  obtain ⟨β,⟨names⟩,sheet,_,low⟩ := data.first e.X.h e.X.F e.X.adm
  obtain ⟨run,take⟩ := ok.actual h s m low
  have inter (u : a.grid.E) (ne : Nonempty (Set.Iio u)) (x : Obj B) :
      (Y u).member x ↔ ∀ v, v < u → (e.X.inputs.event Y β a.history.marks v).selected x := by
    refine (a.physical.later a.history u ne x).trans ?_
    unfold History.pool
    rw [take]
  have small := Correct.small m st D
  obtain ⟨c,_,_,_,sel⟩ := e.X.inputs.assemble run small inter ok.frozen low
  have pick := sel.trans take.symm
  obtain ⟨pay,shift,send⟩ := ok.comparison chk low data sheet run small sel pick g.priced reg
  have uniq (u : Carrier Y) (r : u.chosen = c.chosen) : u = c := by cases u; cases c; congr
  refine ⟨a.grid.E,inferInstance,D.events,Y,a.grid.first,ok.raw,⟨{
    clock := D.clock
    mid := a.grid.mid
    last := a.grid.last
    bottom := fun u => (a.grid.bounds u).1
    len := f.tar.len
    cuts := pay.cursors
    β := β
    marks := a.history.marks
    table := data
    names := names
    sheet := sheet
    least := low
    small := small
    run := run
    inter := inter
    storage := R5HighPay.stored e.R e.X.names
    frozen := ok.frozen
    prices := ?_
    trace := Window.choices m b st rfl h.each
    size := ?_
    move := fun u v l r => shift u v l r _
    change := fun _ _ u v l r => shift u v l r _
    send := ?_
    initialTrace := Window.windows m b st rfl (h.initial low)
    localTrace := fun u _ => Window.windows m b st rfl (h.named u)
    body := ?_ }⟩⟩
  · intro u r
    rw [uniq u (r.trans sel.symm)]
    exact ⟨pay.rows⟩
  · intro _ x y l
    change e.X.inputs.p.size x ≤ e.X.inputs.p.size y
    exact le_of_not_gt fun w => l.not_gt (Prod.Lex.left _ _ w)
  · intro u r
    rw [uniq u (r.trans sel.symm)]
    exact send
  intro opt u v k pos t dom w
  have beginAt : e.opening.input.event Y β a.history.marks a.grid.first = e.X.slice e.key := ok.initial low
  have raw : Y a.grid.first = e.X.raw e.key := ok.raw
  erw [beginAt,raw] at opt
  erw [raw]
  obtain ⟨cert,_,_,_⟩ := R5WReselectReview.extended (R5WEqualityAudit.checks (K+1))
  refine R5HighReadback.make e.X e.key pos (q:=v) ?_ t dom e.complete e.reads e.scale
    e.value cert e.book (Y a.grid.last) ?_ opt
  · rintro x ⟨i,r⟩
    obtain ⟨_,_,all,lt⟩ := w i x r
    have start := all a.grid.first
    erw [beginAt,raw] at start
    exact ⟨start.1,start.2,lt⟩
  rintro x ⟨i,r⟩
  obtain ⟨paid,_,all,_⟩ := w i x r
  have mem := c.subset _ _ (by rw [sel]; exact (all a.grid.last).1 : c.chosen a.grid.last x)
  exact congrArg (e.key.value x) ((ok.atMember a.grid.last x mem).trans (paid.trans (congrFun f.len x)))

theorem full (h : R5HighChoice.Normal (B:=B) e) (b : Ready B) (chk : Checks B (K+1) n)
    (st : Stored B T) (sol : Solves (R5HighChoice.full cost point).plan.bodies.tables z (T z))
    (read : Active.Reads (f.book T) cost z)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (ok : f.Correct T cut) (cur : PointAt point (f.book T).history z cut) :
    e.opening.Continues (n+1) K :=
  f.finishAt T b chk st sol (R5HighChoice.full_readsAt f T h sol read ok cur) rfl rfl read reg ok cur

end
end R5HighUp.Fees
