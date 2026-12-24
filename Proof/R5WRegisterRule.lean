import R5WRegisterWire

/-! The history supplied to each clause will be strictly truncated at its own slot. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WClock R5WLogic
noncomputable section

structure Setup (C : Events V E) (H : HeadData V) (n : ℕ) (K S : Type) [LinearOrder K] where
  grid : Five H (n+2)
  chart : Chart C H n
  first : E
  bottom : ∀ e, first ≤ e
  slots : Slots H
  raw : E → Fibre H K S
  data : TableData C raw
  p : Ranking H
  names : BareRun.Named H
  A : Raw (Tests V)
  h : letI := numOrder H; KeyDecode.Numbers A
  D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  adm : letI := numOrder H; letI := numBot (H := H) h; D.admissible = Admissible H

namespace Setup
variable (P : Setup C H n K S)

abbrev tick := P.chart.tick P.grid

def kept (W : Bits V) (a : O H) (e : E) := W (P.tick e (issue a)) (NatPlus.wObj H)

def base (W : Bits V) (e : E) : Fibre H K S := { P.raw e with
  member := fun x => (e = P.first → (P.raw e).member x) ∧
    ∀ u, u < e → W (P.tick u (R5WClock.merge H)) x }

def actual (W : Bits V) (e : E) : Fibre H K S := { P.base W e with
  member := fun x => (P.base W e).member x ∧ (e = P.first → (P.raw e).name x = ↑(zero H) ∨
    ∃ a, P.kept W a e ∧ (P.raw e).name x = ↑a) }

def bad (B : Fibre H K S) (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  B.bad P.D (B.name x) x

def hit (B : Fibre H K S) (a : Label H) (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  Occurs P.D P.p P.A B a x

def initial (W : Bits V) (e : E) (x : Old V) :=
  P.hit (P.base W e) ((P.raw e).name x) x ∧
  (e = P.first → (P.raw e).name x = ↑(zero H)) ∧
  (e ≠ P.first → ∀ y, P.bad (P.base W e) y → (P.raw e).name x ≤ (P.raw e).name y)

def picked (W : Bits V) (e : E) (x : Old V) :=
  W (P.tick e (R5WClock.prepare H)) x ∨
    ∃ a, P.kept W a e ∧ P.hit (P.base W e) ↑a x

def mother (W : Bits V) (e : E) (a : O H) (x : Old V) :=
  P.picked W e x ∧ (P.raw e).name x < ↑a ∧ ∀ j b, P.slots.atSlot x j b → b < a

def accept (W : Bits V) (e : E) (a : O H) :=
  zero H < a ∧ (∀ u, u < e → P.kept W a u) ∧
  ∃ g, Issued H a g ∧ Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
    ∀ j x, At H g j x → P.mother W e a x

def rule : R5WLogic.Rule V := fun W i x => ∃ e,
  (P.tick e (R5WClock.prepare H) = i ∧ P.initial W e x) ∨
  (P.tick e (R5WClock.merge H) = i ∧ P.picked W e x) ∨
  (∃ a, P.tick e (issue a) = i ∧ x = NatPlus.wObj H ∧ P.accept W e a)

variable {W : X → Bits V} {e : X → E} {x : X → Old V} {a : X → O H}

end Setup

theorem pull {W : X → Bits V} (k : Known V Γ W) {Y : Type} {Δ : Set (Y → U)}
    {π : Y → X} (m : Map Δ Γ π) : Known V Δ (W ∘ π) :=
  fun _ b => k _ (m.trans b)

theorem tag_lt {a b : X → Label H} (p : Eval V Γ mark (tag ∘ a)) (q : Eval V Γ mark (tag ∘ b)) :
    Def V Γ (fun z => a z < b z) := by
  refine (Eval.bind p (bounded H) (S := fun z => z.2 < tag (b z.1)) ?_).congr
    fun _ => (strict_tag H).lt_iff_lt
  exact (q.fst mark).bind (bounded H) (S := fun z => z.1.2 < z.2)
    (Def.mem ((Term.snd _ _).fst mark) (Term.snd _ _))

theorem old_tag {a : X → O H} (v : Term Γ (mark ∘ a)) :
    Eval V Γ mark (fun z => tag (↑(a z) : Label H)) :=
  HullTriangle.next_def (x := a ∘ Prod.fst) (y := Prod.snd) (v.fst mark) (Term.snd _ _)

namespace Setup
variable (P : Setup C H n K S) {W : X → Bits V} {e : X → E} {x : X → Old V} {a : X → O H}

theorem isFirst (u : Term Γ (C.code ∘ e)) : Def V Γ (fun z => e z = P.first) :=
  (C.le (g := e) (h := fun _ => P.first) u (Term.const _)).congr fun _ =>
    ⟨fun t => le_antisymm t (P.bottom _),Eq.le⟩

theorem kept_def (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a)) :
    Def V Γ (fun z => P.kept (W z) (a z) (e z)) :=
  P.chart.read P.grid k (e := e) (s := issue ∘ a) (x := fun _ => NatPlus.wObj H) u
    (issue_point (u := a) v) (Term.const _)

theorem test (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) : Field Γ (fun z => P.base (W z) (e z)) := by
  have r : Field {C.code} P.raw := ⟨P.data.member,P.data.label,P.data.less⟩
  have t := r.comp e (show Map Γ {C.code} e by rintro _ rfl; exact u)
  refine ⟨(((P.isFirst u).fst old).imp t.mem).and (Def.all (S := fun z : (X × Old V) × E => z.2 < e z.1.1 → W z.1.1 (P.tick z.2 (R5WClock.merge H)) z.1.2) ?_ C.cover),t.label,t.less⟩
  have l := (C.le (g := fun z : (X × Old V) × E => e z.1.1) (h := Prod.snd)
    ((u.fst old).fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
  exact l.imp (P.chart.read P.grid (pull (pull k (Map.fst Γ old)) (Map.fst _ C.code))
    (e := Prod.snd) (s := fun _ => R5WClock.merge H) (x := fun z => z.1.2)
    (Term.snd _ _) (Eval.constAxis _) ((Term.snd _ _).fst _))

theorem initial_def (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) :
    Def V Γ (fun z => P.initial (W z) (e z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have f := P.test k u
  have q := f.name v
  have b := P.isFirst u
  refine (f.hit P.names P.h P.p v q P.D P.adm).and ((b.imp ?_).and (b.neg.imp (allOld H ?_)))
  · exact ((Eval.of_term mark_inj (Term.const (mark (tag (↑(zero H) : Label H)))) :
      Eval V Γ mark (fun _ => tag (↑(zero H) : Label H))).bind (bounded H) q).congr
      fun z => (strict_tag H).injective.eq_iff (a := (P.raw (e z)).name (x z)) (b := ↑(zero H))
  intro Y Δ π m y t
  have r := f.comp π m
  have l := r.name t
  refine (r.bad P.h t l P.D P.adm).imp ?_
  exact (tag_lt (a := fun z => (P.raw (e (π z))).name (y z))
    (b := fun z => (P.raw (e (π z))).name (x (π z))) l (q.comp π m)).neg.congr fun _ => not_lt

theorem picked_def (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) (v : Term Γ (old ∘ x)) :
    Def V Γ (fun z => P.picked (W z) (e z) (x z)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  refine (P.chart.read P.grid k (e := e) (s := fun _ => R5WClock.prepare H) (x := x) u
    (Eval.constAxis _) v).or (exOrd ?_)
  intro Y Δ π m a t
  exact (P.kept_def (pull k m) (e := e ∘ π) (a := a) (m.term u) t).and
    (((P.test k u).comp π m).hit P.names P.h P.p (x := x ∘ π) (a := fun z => (↑(a z) : Label H))
      (m.term v) (old_tag (a := a) t) P.D P.adm)

theorem mother_def (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a))
    (t : Term Γ (old ∘ x)) : Def V Γ (fun z => P.mother (W z) (e z) (a z) (x z)) := by
  refine (P.picked_def k u t).and ((tag_lt (a := fun z => (P.raw (e z)).name (x z))
    (b := fun z => (↑(a z) : Label H)) ((P.test k u).name t) (old_tag v)).and (allNum H ?_))
  intro Y Δ π m j l
  refine allOrd ?_
  intro Z Θ ρ r b w
  exact (P.slots.read (r := x ∘ π ∘ ρ) (n := j ∘ ρ) (a := b)
    ((m.trans r).term t) (r.term l) w).imp (lt_mark (x := b) (y := a ∘ π ∘ ρ) w ((m.trans r).term v))

theorem accept_def (k : Known V Γ W) (u : Term Γ (C.code ∘ e)) (v : Term Γ (mark ∘ a)) :
    Def V Γ (fun z => P.accept (W z) (e z) (a z)) := by
  have l := (C.le (g := e ∘ Prod.fst) (h := Prod.snd)
    (u.fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
  have b := P.kept_def (pull k (Map.fst Γ C.code)) (e := Prod.snd) (a := a ∘ Prod.fst)
    (Term.snd _ _) (v.fst C.code)
  refine (lt_mark (x := fun _ => zero H) (y := a) (Term.const _) v).and
    (((l.imp b).all C.cover).and (exOld H ?_))
  intro Y Δ π m g r
  refine (issued_def (a := a ∘ π) (g := g) (m.term v) r).and
    ((HullCatalog.on_def H (x := g) (y := fun _ => NatPlus.wObj H) r (Term.const _)).and (allNum H ?_))
  intro Z Θ ρ d j c
  refine allOld H ?_
  intro T Λ σ f x t
  let h := m.trans (d.trans f)
  exact (at_def H (g := g ∘ ρ ∘ σ) (j := j ∘ σ) (r := x) ((d.trans f).term r) (f.term c) t).imp
    (P.mother_def (pull k h) (e := e ∘ π ∘ ρ ∘ σ) (a := a ∘ π ∘ ρ ∘ σ) (x := x)
      (h.term u) (h.term v) t)

theorem low : Low V P.rule := by
  intro X Γ W k i x d v
  let f := fun (z : X × E) => z.2
  have u : Term (up Γ C.code) (C.code ∘ f) := Term.snd _ _
  have h : Known V (up Γ C.code) (W ∘ Prod.fst) := pull k (Map.fst Γ C.code)
  have b := (P.chart.tick_def P.grid (e := f) (s := fun _ => R5WClock.prepare H)
    u (Eval.constAxis _) (d.fst C.code)).and (P.initial_def h (e := f) (x := x ∘ Prod.fst) u (v.fst C.code))
  have m := (P.chart.tick_def P.grid (e := f) (s := fun _ => R5WClock.merge H)
    u (Eval.constAxis _) (d.fst C.code)).and (P.picked_def h (e := f) (x := x ∘ Prod.fst) u (v.fst C.code))
  have a : Def V (up Γ C.code) (fun z => ∃ a, P.tick z.2 (issue a) = i z.1 ∧
      x z.1 = NatPlus.wObj H ∧ P.accept (W z.1) z.2 a) := by
    refine exOrd ?_
    intro Y Δ π p a t
    exact (P.chart.tick_def P.grid (e := f ∘ π) (s := issue ∘ a) (p.term u)
      (issue_point (u := a) t) (p.term (d.fst C.code))).and
      ((eq_old_def (x := x ∘ Prod.fst ∘ π) (y := fun _ => NatPlus.wObj H)
        (p.term (v.fst C.code)) (Term.const _)).and
        (P.accept_def (pull h p) (e := f ∘ π) (a := a) (p.term u) t))
  exact (b.or (m.or a)).ex C.cover

theorem table (g : U) : TableData C (P.actual (view V g)) := by
  let W := fun _ : E => view V g
  have k : Known V {C.code} W := known_view (Term.const g)
  have u : Term {C.code} C.code := .inl rfl
  have f := P.test k (e := id) u
  refine ⟨f.mem.and (((P.isFirst (e := id) u).fst old).imp (Def.or ?_ (exOrd ?_))),f.label,f.less⟩
  · exact ((Eval.of_term mark_inj (Term.const (mark (tag (↑(zero H) : Label H)))) :
      Eval V (up {C.code} old) mark (fun _ => tag (↑(zero H) : Label H))).bind
      (bounded H) f.label).congr fun z => (strict_tag H).injective.eq_iff
        (a := (P.raw z.1).name z.2) (b := ↑(zero H))
  intro Y Δ π m a t
  exact (P.kept_def (pull k ((Map.fst _ old).trans m)) (e := Prod.fst ∘ π) (a := a)
    (m.term (u.fst old)) t).and (((old_tag (a := a) t).bind (bounded H) (f.label.comp π m)).congr
      fun z => (strict_tag H).injective.eq_iff (a := (P.raw (π z).1).name (π z).2) (b := ↑(a z)))

theorem flags (g : U) : Def V (up {C.code} mark) (fun z => P.kept (view V g) z.2 z.1) :=
  P.kept_def (known_view (Term.const g)) (e := Prod.fst) (a := Prod.snd)
    ((show Term {C.code} C.code from .inl rfl).fst _) (Term.snd _ _)
end Setup
end
end R5WRegister
