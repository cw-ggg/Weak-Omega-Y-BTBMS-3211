import R5HighCutsPath

/-! A single evaluation of the flags, with no current flag among its inputs. -/
set_option autoImplicit false
namespace R5HighCuts
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {a b : O H}

/-- `seed` already includes the hit in the initial fibre. `short` tests
both the residual name and the frozen slots against the issuing name. -/
structure Slice (H : HeadData V) where
  prior : O H → Prop
  seed : Old V → Prop
  hit : O H → Old V → Prop
  short : O H → Old V → Prop
  down : ∀ a b x, short a x → hit b x → b < a
  same : ∀ b c x, hit b x → hit c x → b = c

namespace Slice
variable (s : Slice H) {F : O H → Prop}

def pick (F : O H → Prop) (x : Old V) := s.seed x ∨ ∃ a, F a ∧ s.hit a x

def accept (F : O H → Prop) (a : O H) :=
  zero H < a ∧ s.prior a ∧ ∃ g, Issued H a g ∧
    Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
    ∀ j x, At H g j x → s.pick F x ∧ s.short a x

def ready := s.accept (fun b => zero H < b)

def edge (a b : O H) := s.ready a ∧ ∃ g, Issued H a g ∧
  ∃ j x, At H g j x ∧ ¬s.seed x ∧ s.hit b x

def kept := Keep s.ready s.edge

def selected := s.pick s.kept

theorem earlier (a b : O H) (e : s.edge a b) : b < a := by
  obtain ⟨⟨_,_,u,t,_,q⟩,v,l,j,x,m,_,h⟩ := e
  obtain rfl := issued_unique t l
  exact s.down a b x (q j x m).2 h

theorem unfold_accept (positive : ∀ b, F b → zero H < b) (a : O H) :
    s.accept F a ↔ s.ready a ∧ ∀ b, s.edge a b → F b := by
  constructor
  · rintro ⟨z,l,g,i,m,q⟩
    refine ⟨⟨z,l,g,i,m,?_⟩,?_⟩
    · intro j x t
      obtain ⟨p,k⟩ := q j x t
      refine ⟨?_,k⟩
      rcases p with p|⟨b,f,h⟩
      · exact .inl p
      exact .inr ⟨b,positive b f,h⟩
    rintro b ⟨_,v,w,j,x,t,n,h⟩
    obtain rfl := issued_unique i w
    obtain ⟨c,f,k⟩ := ((q j x t).1).resolve_left n
    exact s.same c b x k h ▸ f
  rintro ⟨u,f⟩
  obtain ⟨z,l,g,i,m,q⟩ := u
  refine ⟨z,l,g,i,m,?_⟩
  intro j x t
  obtain ⟨p,k⟩ := q j x t
  refine ⟨?_,k⟩
  by_cases h : s.seed x
  · exact .inl h
  obtain ⟨b,_,r⟩ := p.resolve_left h
  exact .inr ⟨b,f b ⟨⟨z,l,g,i,m,q⟩,g,i,j,x,t,h,r⟩,r⟩

theorem solved (a : O H) : s.kept a ↔ s.accept s.kept a :=
  equation.trans (s.unfold_accept (fun _ p => ((equation.mp p).1).1) a).symm

theorem determined (law : ∀ a, F a ↔ s.accept F a)
    (small : Def V {mark} (fun a => ¬ (F a ↔ s.kept a))) : F = s.kept :=
  unique s.earlier (fun a => (law a).trans (s.unfold_accept (fun b p => ((law b).mp p).1) a))
    (fun _ => equation) small

theorem request {g : Old V} {d : Num V → Old V} (i : Issued H a g) (r : Represents H g d) :
    s.kept a ↔ zero H < a ∧ s.prior a ∧ ∀ j, s.selected (d j) ∧ s.short a (d j) := by
  rw [s.solved]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,t,_,p⟩ j
    obtain rfl := issued_unique t i
    exact p j _ ((r.2 j _).mpr rfl)
  intro p
  exact ⟨g,i,r.1,fun j x h => (r.2 j x).mp h ▸ p j⟩

theorem empty (z : ∀ x, ¬s.seed x) (k : ∀ b x, ¬s.hit b x) :
    (∀ a, ¬s.kept a) ∧ ∀ x, ¬s.selected x := by
  have none (x) : ¬s.selected x := by
    rintro (p|⟨b,_,p⟩)
    · exact z _ p
    exact k b _ p
  refine ⟨?_,none⟩
  intro a p
  obtain ⟨_,_,g,_,d,q⟩ := (s.solved a).mp p
  let j := (BareNumbers.numbers H).zero
  obtain ⟨x,t,_⟩ := d.2 _ (NatPlus.mem H j)
  exact none x (q j x t).1

structure Readable (Γ : Set (X → U)) (s : X → Slice H) : Prop where
  prior : ∀ {Y : Type} {Δ : Set (Y → U)} {π : Y → X}, Map Δ Γ π → ∀ a : Y → O H,
    Term Δ (mark ∘ a) → Def V Δ (fun z => (s (π z)).prior (a z))
  seed : ∀ {Y : Type} {Δ : Set (Y → U)} {π : Y → X}, Map Δ Γ π → ∀ x : Y → Old V,
    Term Δ (old ∘ x) → Def V Δ (fun z => (s (π z)).seed (x z))
  hit : ∀ {Y : Type} {Δ : Set (Y → U)} {π : Y → X}, Map Δ Γ π → ∀ (a : Y → O H) (x : Y → Old V),
    Term Δ (mark ∘ a) → Term Δ (old ∘ x) → Def V Δ (fun z => (s (π z)).hit (a z) (x z))
  short : ∀ {Y : Type} {Δ : Set (Y → U)} {π : Y → X}, Map Δ Γ π → ∀ (a : Y → O H) (x : Y → Old V),
    Term Δ (mark ∘ a) → Term Δ (old ∘ x) → Def V Δ (fun z => (s (π z)).short (a z) (x z))

namespace Readable
variable {s : X → Slice H} (w : Readable Γ s) {Y : Type} {Δ : Set (Y → U)} {π : Y → X}
include w

theorem ready_def (m : Map Δ Γ π) (a : Y → O H) (v : Term Δ (mark ∘ a)) :
    Def V Δ (fun z => (s (π z)).ready (a z)) := by
  refine (lt_mark (x := fun _ => zero H) (y := a) (Term.const _) v).and
    ((w.prior m a v).and (exOld H ?_))
  intro A Λ τ k g u
  refine (issued_def (a := a ∘ τ) (g := g) (k.term v) u).and
    ((HullCatalog.on_def H (x := g) (y := fun _ => NatPlus.wObj H) u (Term.const _)).and (allNum H ?_))
  intro B Ω ρ l j t
  refine allOld H ?_
  intro C Ξ σ f x r
  let h := k.trans (l.trans f)
  refine (at_def H (g := g ∘ ρ ∘ σ) (j := j ∘ σ) (r := x) ((l.trans f).term u) (f.term t) r).imp
    ((Def.or (w.seed (m.trans h) x r) (exOrd ?_)).and
      (w.short (m.trans h) (a ∘ τ ∘ ρ ∘ σ) x (h.term v) r))
  intro Z Θ μ d b p
  exact (lt_mark (x := fun _ => zero H) (y := b) (Term.const _) p).and
    (w.hit ((m.trans h).trans d) b (x ∘ μ) p (d.term r))

theorem edge_def (m : Map Δ Γ π) (a b : Y → O H) (v : Term Δ (mark ∘ a))
    (u : Term Δ (mark ∘ b)) : Def V Δ (fun z => (s (π z)).edge (a z) (b z)) := by
  refine (w.ready_def m a v).and (exOld H ?_)
  intro A Λ τ k g y
  refine (issued_def (a := a ∘ τ) (g := g) (k.term v) y).and (existsNum H ?_)
  intro B Ω ρ l j t
  refine exOld H ?_
  intro C Ξ σ f x r
  let h := k.trans (l.trans f)
  exact (at_def H (g := g ∘ ρ ∘ σ) (j := j ∘ σ) (r := x) ((l.trans f).term y) (f.term t) r).and
    ((w.seed (m.trans h) x r).neg.and (w.hit (m.trans h) (b ∘ τ ∘ ρ ∘ σ) x (h.term u) r))

theorem kept_def (m : Map Δ Γ π) (a : Y → O H) (v : Term Δ (mark ∘ a)) :
    Def V Δ (fun z => (s (π z)).kept (a z)) :=
  keep_def (a := a) (R := fun z => (s (π z)).edge) (T := fun z => (s (π z)).ready)
    (fun _ k => w.edge_def (m.trans k)) (fun _ k => w.ready_def (m.trans k)) v

theorem selected_def (m : Map Δ Γ π) (x : Y → Old V) (r : Term Δ (old ∘ x)) :
    Def V Δ (fun z => (s (π z)).selected (x z)) := by
  refine (w.seed m x r).or (exOrd ?_)
  intro Z Θ τ h a p
  exact (w.kept_def (m.trans h) a p).and (w.hit (m.trans h) a (x ∘ τ) p (h.term r))
end Readable

#print axioms solved
#print axioms determined
#print axioms request
#print axioms Readable.kept_def
#print axioms Readable.selected_def
end Slice
end R5HighCuts
