import R5HighUpCut

/-! 冻结位名界只在命中列上读取。每个后切命中者都来自原池，
故首切使用的同一个三层有序对测试在后切也充分。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5WDescent R5WChoose R5HighEvents Selection
open R5HighAux.Old (Code Tables Oracle Solves earlier)
open R5HighCuts (Slice Inputs)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) {p : Programs K n}

def guards (K n : ℕ) : Tables K (n+6) := fun i =>
  (R5HighAux.Old.pureCode K (i.val+1) R5HighRoot.guard_def).choose

namespace Fees

theorem anchor (u : (f.book T).grid.E) (x : Obj B) (m : ((f.book T).Y u).member x) :
    (e.X.raw e.key).member x := by
  rcases ((f.book T).grid.bounds u).1.eq_or_lt with a|a
  · rw [← a,f.first T] at m
    exact m
  have y : (e.X.slice e.key).selected x := (f.book T).physical.anchored (f.book T).history a m
  rcases y with h|⟨_,_,h⟩ <;> exact e.X.hit_mem _ h

theorem small_iff {u : (f.book T).grid.E} {x : Obj B} (m : ((f.book T).Y u).member x)
    (a : O B.H) : R5HighRoot.bounded B a x ↔
      ((f.book T).Y u).name x < ↑a ∧ ∀ j b, e.X.inputs.slots.atSlot x j b → b < a := by
  rw [R5HighRoot.slots_iff e.X e.key (f.anchor T u x m)]
  have low (w : (f.book T).grid.E) (k : ((f.book T).Y w).member x)
      (s : ∀ j b, e.X.inputs.slots.atSlot x j b → b < a) : ((f.book T).Y w).name x < ↑a := by
    rcases (f.book T).physical.frozen (f.book T).history e.X.names (P:=e.X.inputs) rfl w x k with l|⟨j,b,l,q⟩
    · rw [l]; exact WithBot.bot_lt_coe _
    rw [q]; exact WithBot.coe_lt_coe.mpr (s j b l)
  refine ⟨fun h => ⟨low u m h.2,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  rw [← f.first T]
  apply low _ _ h.2
  rw [f.first T]
  exact f.anchor T u x m

variable {β : (f.book T).grid.E → Label B.H}

section
variable (cut : (f.book T).grid.E → Obj B → Num B.V)

theorem inFibre {u : (f.book T).grid.E} {x : Obj B} {b : Label B.H}
    (h : e.X.inputs.hit ((f.fibres T cut) u) b x) : ((f.fibres T cut) u).member x := by
  letI := numBot (H:=B.H) e.X.inputs.h
  obtain ⟨_,t,rfl⟩ := hit_bad e.X.inputs.h e.X.inputs.p _ b x e.X.inputs.D h
  exact (t.2.1 _).1

variable (ok : f.Correct T cut)

include ok

theorem shortAt {u : (f.book T).grid.E} {x : Obj B} (m : (f.fibres T cut u).member x)
    (a : O B.H) : R5HighRoot.bounded B a x ↔
      (f.fibres T cut u).name x < ↑a ∧ ∀ j b, e.X.inputs.slots.atSlot x j b → b < a := by
  rw [ok.name m]
  exact f.small_iff T m a

def inspect (β : (f.book T).grid.E → Label B.H) (u : (f.book T).grid.E) : Slice B.H :=
  let s := e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks u
  { s with short := R5HighRoot.bounded B
           down := fun a b x l h => s.down a b x ((f.shortAt T cut ok (f.inFibre T cut h) a).mp l) h }

theorem ready_eq (u : (f.book T).grid.E) : (f.inspect T cut ok β u).ready =
    (e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks u).ready := by
  funext a
  refine propext (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun g =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun x =>
      imp_congr Iff.rfl (and_congr_right fun h => ?_))))))
  apply f.shortAt T cut ok (u:=u)
  rcases h with h|⟨_,_,h⟩ <;> exact f.inFibre T cut h

theorem decodesAt (h : p.Reads (f.book T).history z e.X.inputs (f.fibres T cut))
    (s : p.short = guards K n) (m : p.plan.Matches (f.book T).history z)
    (l : (letI := numBot (H:=B.H) e.X.h; ∀ u, (∃ a v, (f.fibres T cut u).candidate e.X.F a v) → (f.fibres T cut u).leastBad e.X.F (β u))) : ∀ u : (f.book T).grid.E, ∀ k : (ofLex u.val).1.val ≠ 0,
      (p.plan.rows (ofLex u.val).1 k).Matches (earlier (T z) (ofLex u.val).1 (ofLex u.val).2)
        (ofLex u.val).2 z (e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks u) := by
  intro u k
  let i := (ofLex u.val).1
  let t := (ofLex u.val).2
  let J := earlier (T z) i t
  let a := p.plan.fields i k
  have matchInspected : a.atoms.Matches J t z (f.inspect T cut ok β u) := by
    apply R5HighBody.Local.toAtoms
    refine ⟨(m.onStage i t).mpr ?_,m.past u,R5HighBody.issued_eval J _,
      fun x => Selection.seed (h u) x (l u),?_,?_⟩
    · unfold i t; rw [Prod.mk.eta,toLex_ofLex]; exact u.property
    · intro b x
      refine Iff.trans ?_ (R5HighRoot.Search.hit_eval (positive_eval (h u) b) x)
      simp only [a,Plan.fields,Programs.plan]
      exact R5HighBody.use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl)
    intro b x
    change (p.short i).eval J (Hist.cons (ordObj B b) (Hist.cons x (R5HighBody.base t z))) ↔
      R5HighRoot.bounded B b x
    rw [s,guards,(R5HighAux.Old.pureCode K (i.val+1) R5HighRoot.guard_def).choose_spec]
    simp only [Hist.cons,ordObj,(obj_inj B.H).eq_iff,exists_eq_left]
  refine ⟨matchInspected.active,?_,?_,matchInspected.seed,matchInspected.hit⟩
  · intro b
    rw [← f.ready_eq T cut ok u]; exact matchInspected.ready b
  intro b c
  refine (matchInspected.edge b c).trans ?_
  unfold Slice.edge
  rw [f.ready_eq T cut ok]
  exact Iff.rfl

end

theorem decodes (h : p.Reads (f.book T).history z e.X.inputs (f.book T).Y)
    (s : p.short = guards K n) (m : p.plan.Matches (f.book T).history z)
    (l : f.Lowest T β) : f.Decodes T p.plan.rows β :=
  f.decodesAt T (f.book T).physical.L.point ⟨fun _ => rfl,fun _ _ _ => rfl⟩ h s m l

/-- 同一游标程序同时满足内层读位与外层有界图要求。 -/
theorem finish (b : Ready B) (chk : Checks B (K+1) n) (st : R5HighAux.Old.Stored B T)
    (sol : Solves p.plan.bodies.tables z (T z))
    (h : p.Reads (f.book T).history z e.X.inputs (f.book T).Y)
    (s : p.short = guards K n)
    {cost : Active.Registry K n} (act : p.active = Active.stages (Active.register cost))
    (read : Active.Reads (f.book T) cost z)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    {point : Tables K (n+6)} (cur : Point point (f.book T).history z (f.book T).physical.L)
    (body : f.Readback T) : e.opening.Continues (n+1) K := by
  have m := f.matchesPlan T sol h (by rw [act]; exact Active.onStage _ _ read)
  have g : (f.book T).Graph := (f.book T).graph_of_reads read st rfl
  let a := f.book T
  let D : a.grid.Detectable := g.detectable
  have data := m.data st rfl D a.physical e.key e.X.names
    (R5WCrossStep.origin e.R e.X.names e.X.ad).stock_def (cur.calculate st rfl D) rfl
  letI := numBot (H:=B.H) e.X.h
  obtain ⟨β,⟨names⟩,sheet,_,low⟩ := data.first e.X.h e.X.F e.X.adm
  exact f.continues T (start:=p.plan.start) (rows:=p.plan.rows) chk st sol g reg data low names sheet
    (f.decodes T h s m low) (Window.choices m b st rfl h.each)
    (Window.windows m b st rfl (h.initial low)) (fun u _ => Window.windows m b st rfl (h.named u)) body

end Fees
end
end R5HighUp
