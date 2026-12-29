import R5HighUpGuard

/-! 可读补全产生整个旧部上的名图与比较图，成员和实选位均由原表给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000
namespace R5HighUp.Fees
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose R5HighEvents Selection
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Code Tables Oracle Solves earlier Stored)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} {f : Fees (B:=B) e}
    {T : Obj B → Oracle K (n+6) B} {cut : (f.book T).grid.E → Obj B → Num B.V}
    {p : Programs K n} {β : (f.book T).grid.E → Label B.H}

abbrev LowestAt (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B)
    (cut : (f.book T).grid.E → Obj B → Num B.V) (β : (f.book T).grid.E → Label B.H) :=
  letI := numBot (H:=B.H) e.X.h
  ∀ u, (∃ a v, (f.fibres T cut u).candidate e.X.F a v) → (f.fibres T cut u).leastBad e.X.F (β u)

namespace Correct

theorem data (m : p.plan.Matches (f.book T).history z) (st : Stored B T)
    (D : (f.book T).grid.Detectable)
    (read : Calc B.H (up {D.events.code} old) (fun y => cut y.1 y.2)) :
    TableData D.events (f.fibres T cut) := by
  let C := D.events
  have t : Term {C.code} C.code := .inl rfl
  refine ⟨m.member st rfl D (f.book T).physical
    (R5WCrossStep.origin e.R e.X.names e.X.ad).stock_def,?_,?_⟩
  · refine (read.fst mark).bind (numbers B.H) (S:=fun z => R5WChoose.tag
      (R5WFreeze.label e.R B.H z.1.1.2 z.2) = z.1.2) ?_
    exact R5WFreeze.label_def e.R e.X.names
      (u:=fun z : (((f.book T).grid.E × Obj B) × O B.H) × Num B.V => z.1.1.2) (t:=Prod.snd)
      (d:=fun z : (((f.book T).grid.E × Obj B) × O B.H) × Num B.V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V:=B.V))) (old (V:=B.V))
  have r : Calc B.H Δ (fun z => cut z.1.1 z.2) := by
    apply read.comp (fun z : ((f.book T).grid.E × Obj B) × Obj B => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = D.events.code := hj
    exact (t.fst _).fst _
  refine (read.fst old).bind (numbers B.H) (S:=fun z => e.key.value z.1.1.2 z.2 <
    e.key.value z.1.2 (cut z.1.1.1 z.1.2)) ?_
  refine (r.fst nat).bind (numbers B.H) (S:=fun z => e.key.value z.1.1.1.2 z.1.2 <
    e.key.value z.1.1.2 z.2) ?_
  apply e.key.less.comp (fun z : ((((f.book T).grid.E × Obj B) × Obj B) × Num B.V) × Num B.V =>
    (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _

variable (ok : f.Correct T cut)
include ok

theorem base (l : f.LowestAt T cut β) : β (f.book T).grid.first = ↑(zero B.H) := by
  letI := numBot (H:=B.H) e.X.h
  have h := l (f.book T).grid.first
  rw [ok.raw] at h
  have j := h e.bad
  obtain ⟨x,t⟩ := e.least.1
  obtain ⟨y,w⟩ := j.1
  exact le_antisymm (j.2 _ _ t) (e.least.2 _ _ w)

theorem initial (l : f.LowestAt T cut β) :
    e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks (f.book T).grid.first =
      e.X.slice e.key :=
  e.X.event e.key (fun u => ((f.book T).grid.bounds u).1.not_gt) ok.raw (ok.base l)

theorem matchesPlan (sol : Solves p.plan.bodies.tables z (T z))
    (h : p.Reads (f.book T).history z e.X.inputs (f.fibres T cut))
    (act : ∀ i t, (p.active i).eval (earlier (T z) i t) (R5HighBody.base t z) ↔
      (f.book T).grid.Valid (toLex (i,t))) : p.plan.Matches (f.book T).history z := by
  have r : (positive (p.search 0)).Agrees e.X e.key z := by
    intro u
    have t := h (f.book T).grid.first
    rw [ok.raw] at t
    have s := positive_eval t u
    change (positive (p.search 0)).Valid (earlier (T z) 0 (R5HighRoot.bottom K B))
      (HeadClock.OldDef.Hist.cons (HeadClock.OldDef.ordObj B u) (R5HighBody.base (R5HighRoot.bottom K B) z))
        e.X.inputs (e.X.raw e.key) ↑u at s
    rw [R5HighRoot.Syntax.mask] at s
    exact s
  have a : p.plan.bodies.start = (positive (p.search 0)).start := rfl
  exact ⟨sol,act,R5HighRoot.flags e.X e.key _ a sol r.hits,R5HighRoot.members e.X e.key _ a sol r.hits⟩

theorem actual (h : p.Reads (f.book T).history z e.X.inputs (f.fibres T cut))
    (s : p.short = guards K n) (m : p.plan.Matches (f.book T).history z)
    (l : f.LowestAt T cut β) :
    e.X.inputs.Runs (f.fibres T cut) β (f.book T).history.marks ∧
    (f.book T).history.pick =
      fun u => (e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks u).selected := by
  have d := f.decodesAt T cut ok h s m l
  constructor
  · intro u a
    conv_lhs => unfold History.marks
    split
    · next w => rw [(Grid.first_iff u).mp w,ok.initial l]; exact Iff.rfl
    exact R5HighBody.solves_flag (start:=p.plan.start) (R:=p.plan.rows) m.sol (d _ ‹_›) a
  funext u x
  apply propext
  unfold History.pick
  split
  · next w => rw [(Grid.first_iff u).mp w,ok.initial l]; exact Iff.rfl
  exact R5HighBody.solves_chosen (start:=p.plan.start) (R:=p.plan.rows) m.sol (d _ ‹_›) x

omit ok in
theorem small (m : p.plan.Matches (f.book T).history z) (st : Stored B T)
    (D : (f.book T).grid.Detectable) :
    Def B.V (up {D.events.code} mark) (fun y => (f.book T).history.marks y.2 y.1) := by
  have u : Term {D.events.code} D.events.code := .inl rfl
  refine Def.congr (P:=fun y : (f.book T).grid.E × O B.H =>
    T z (ofLex y.1.val).1 (ofLex y.1.val).2 (R5HighBody.flag B y.2)) ?_ (fun y => m.marks y.2 y.1)
  refine D.via (e:=Prod.fst) (u.fst mark) (fun y s => T z (ofLex s).1 (ofLex s).2
    (R5HighBody.flag B y.2)) ?_
  intro Y Δ π r i t v
  exact R5HighBody.flag_bound st i (t:=t) (z:=fun _ => z) (f:=Prod.snd ∘ π) v
    (Term.const _) (r.term (Term.snd _ _))

end Correct
end
end R5HighUp.Fees
