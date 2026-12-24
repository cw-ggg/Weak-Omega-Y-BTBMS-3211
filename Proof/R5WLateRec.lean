import R5WEarlyStage
import R5WGoodPartLeast

/-! 旧票据可重号。沿实戳归纳，在一个反射层内同时重建所有前段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WDescent R5WChoose R5WArrivals R5WEarly
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {n : ℕ} {M : Thin.Model true (n+1) V} [LinearOrder E] {C : Events V E}
  {e : Old V → E} {P : Old V → Prop}

theorem ticket_induction (H : HeadData V) (clock : Stamped C)
    (ev : BoundedDef.Eval V {old} C.code e) (p : BoundedDef.Def V {old} P)
    (step : ∀ i, (∀ j, e j < e i → P j) → P i) : ∀ i, P i := by
  have d : BoundedDef.Def V {C.code} (fun u => ∀ i, e i = u → P i) := by
    refine HullTriangle.allOld H ?_
    intro Y Δ π m x l
    refine BoundedDef.Def.imp ?_ (p.comp x (by rintro _ rfl;exact l))
    apply BoundedDef.Def.comp ev (fun z => (x z,π z))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact m.term (.inl rfl)
    obtain rfl : j = old := h
    exact l
  suffices ok : ∀ u i, e i = u → P i from fun i => ok _ i rfl
  apply clock.induction H d
  rintro _ ih i rfl
  exact step i fun j l => ih _ l j rfl

abbrev Ternary (V : ℕ → U → U → Prop) := (Old V × Old V) × Old V → Prop

structure Piece (H : HeadData V) where
  b : Old V
  seed : Old V
  lt : Old V
  rule : Ternary V
  test : Def H (up (up {old} old) old) rule

namespace Piece
variable (A : Piece H)

def Before (i j : Old V) := Graph.Entry (part V) A.lt i j

def Input (s i y : Old V) := Mem (part V) y A.seed ∧
  ∀ j, Mem (part V) j A.b → A.Before j i → Graph.Entry (part V) s j y

def Valid (s t : Old V) := ∀ i, Mem (part V) i A.b → ¬ A.Before t i →
  ∃ v, Reads A.b v (A.Input s i) ∧ ∀ y, Mem (part V) y A.b →
    (Graph.Entry (part V) s i y ↔ A.rule ((i,y),v))

variable {s t i y v : X → Old V}
open R5WFreeze.Safe (entry_old_def allOld exOld)
theorem before_def (l : Term H Γ (old ∘ i)) (r : Term H Γ (old ∘ y)) :
    Def H Γ (fun z => A.Before (i z) (y z)) :=
  entry_old_def (x := i) (y := y) (z := fun _ => A.lt) (.const H (.old A.lt.property)) l r

theorem rule_def (l : Term H Γ (old ∘ i)) (r : Term H Γ (old ∘ y)) (w : Term H Γ (old ∘ v)) :
    Def H Γ (fun z => A.rule ((i z,y z),v z)) := by
  apply A.test.comp (fun z => ((i z,y z),v z))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,h⟩,rfl⟩⟩,rfl⟩)
  · exact w
  · exact r
  obtain rfl : j = old := h
  exact l

theorem input_def (a : Term H Γ (old ∘ s)) (l : Term H Γ (old ∘ i)) (r : Term H Γ (old ∘ y)) :
    Def H Γ (fun z => A.Input (s z) (i z) (y z)) := by
  refine (Def.mem r (.const H (.old A.seed.property))).and (allOld H ?_)
  intro Y Δ π m j u
  exact (Def.mem u (.const H (.old A.b.property))).imp
    ((A.before_def (i := j) (y := i ∘ π) u (m.term l)).imp
      (entry_old_def (x := j) (y := y ∘ π) (z := s ∘ π) (m.term a) u (m.term r)))

theorem reads_def (a : Term H Γ (old ∘ s)) (l : Term H Γ (old ∘ i)) (r : Term H Γ (old ∘ v)) :
    Def H Γ (fun z => Reads A.b (v z) (A.Input (s z) (i z))) := by
  refine allOld H ?_
  intro Y Δ π m x u
  exact (Def.mem u (.const H (.old A.b.property))).imp ((Def.mem u (m.term r)).iff
    (A.input_def (s := s ∘ π) (i := i ∘ π) (y := x) (m.term a) (m.term l) u))

theorem valid_def (a : Term H Γ (old ∘ s)) (k : Term H Γ (old ∘ t)) :
    Def H Γ (fun z => A.Valid (s z) (t z)) := by
  refine allOld H ?_
  intro Y Δ π m i l
  refine (Def.mem l (.const H (.old A.b.property))).imp
    ((A.before_def (i := t ∘ π) (y := i) (m.term k) l).neg.imp (exOld H ?_))
  intro Z Θ ρ f v w
  refine (A.reads_def (s := s ∘ π ∘ ρ) (i := i ∘ ρ) (v := v)
    ((m.trans f).term a) (f.term l) w).and (allOld H ?_)
  intro W Λ σ j y r
  have p := f.trans j
  exact (Def.mem r (.const H (.old A.b.property))).imp
    ((entry_old_def (x := i ∘ ρ ∘ σ) (y := y) (z := s ∘ π ∘ ρ ∘ σ)
      ((m.trans p).term a) (p.term l) r).iff
      (A.rule_def (i := i ∘ ρ ∘ σ) (y := y) (v := v ∘ σ) (p.term l) r (j.term w)))

def EvalRow (s i y : Old V) := ∃ v, Reads A.b v (A.Input s i) ∧ A.rule ((i,y),v)

def ReadBack (i y : Old V) := ∃ s, A.Valid s i ∧ Graph.Entry (part V) s i y

theorem eval_def (s : Old V) : Def H (up {old} old) (fun z => A.EvalRow s z.1 z.2) := by
  have t : Term H {old} (old (V := V)) := .inl rfl
  refine exOld H ?_
  intro Y Δ π m v w
  have a := m.term (t.fst old)
  exact (A.reads_def (s := fun _ => s) (i := Prod.fst ∘ π) (v := v) (.const H (.old s.property)) a w).and
    (A.rule_def (i := Prod.fst ∘ π) (y := Prod.snd ∘ π) (v := v) a (m.term (Term.snd H _ _)) w)

theorem read_def : Def H (up {old} old) (fun z => A.ReadBack z.1 z.2) := by
  have t : Term H {old} (old (V := V)) := .inl rfl
  refine exOld H ?_
  intro Y Δ π m s w
  have a := m.term (t.fst old)
  exact (A.valid_def (s := s) (t := Prod.fst ∘ π) w a).and
    (entry_old_def (x := Prod.fst ∘ π) (y := Prod.snd ∘ π) (z := s) w a (m.term (Term.snd H _ _)))

end Piece
end R5WLate
