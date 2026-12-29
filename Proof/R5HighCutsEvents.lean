import R5HighCutsSlice
import R5WRegisterRule

/-! Grid-independent cuts. The input table at each event is the preselection
fibre, so its greedy hits are determined before computing the new flags. -/
set_option autoImplicit false
namespace R5HighCuts
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {F : O H → E → Prop}

structure Inputs (H : HeadData V) where
  slots : Slots H
  p : Ranking H
  A : Raw (Tests V)
  h : letI := numOrder H; KeyDecode.Numbers A
  D : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  adm : letI := numOrder H; letI := numBot (H := H) h; D.admissible = Admissible H

namespace Inputs
variable (P : Inputs H)

def hit (B : Fibre H K S) (a : Label H) (x : Old V) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  Occurs P.D P.p P.A B a x

theorem name {B : Fibre H K S} {a : Label H} {x : Old V} (m : P.hit B a x) : B.name x = a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨_,t,rfl⟩ := hit_bad P.h P.p B a x P.D m
  exact (t.2.1 _).2

def event (T : E → Fibre H K S) (β : E → Label H) (F : O H → E → Prop) (e : E) : Slice H where
  prior a := ∀ u, u < e → F a u
  seed := P.hit (T e) (β e)
  hit b := P.hit (T e) ↑b
  short a x := (T e).name x < ↑a ∧ ∀ j b, P.slots.atSlot x j b → b < a
  down _ _ _ l h := WithBot.coe_lt_coe.mp (P.name h ▸ l.1)
  same _ _ _ h k := WithBot.coe_injective ((P.name h).symm.trans (P.name k))

theorem readable (names : BareRun.Named H) (w : TableData C T) (q : Sheet C T β)
    (k : Def V (up {C.code} mark) (fun z => F z.2 z.1)) :
    Slice.Readable {C.code} (P.event T β F) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have u : Term {C.code} C.code := .inl rfl
  constructor
  · intro Y Δ π m a v
    have l := (C.le (g := π ∘ Prod.fst) (h := Prod.snd)
      ((m.term u).fst C.code) (Term.snd _ _)).neg.congr fun _ => not_le
    have b : Def V (up Δ C.code) (fun z => F (a z.1) z.2) := by
      apply k.comp (fun z : Y × E => (z.2,a z.1))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact v.fst _
      obtain rfl : j = C.code := hj
      exact Term.snd _ _
    exact (l.imp b).all C.cover
  · intro Y Δ π m x t
    apply (occurs_def names P.h q P.p P.D P.adm).comp (fun z => (π z,x z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t
    obtain rfl : j = C.code := hj
    exact m.term u
  · intro Y Δ π m a x v t
    exact w.cell names P.h P.p (e := π) (x := x) (a := fun z => (↑(a z) : Label H))
      (m.term u) t (R5WRegister.old_tag v) P.D P.adm
  intro Y Δ π m a x v t
  have z : Eval V Δ mark (fun y => tag ((T (π y)).name (x y))) := by
    apply w.label.comp (fun y => (π y,x y))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t
    obtain rfl : j = C.code := hj
    exact m.term u
  refine (R5WRegister.tag_lt (a := fun y => (T (π y)).name (x y))
    (b := fun y => (↑(a y) : Label H)) z (R5WRegister.old_tag v)).and (allNum H ?_)
  intro Z Θ σ h j l
  refine allOrd ?_
  intro B Λ ρ r b w
  exact (P.slots.read (r := x ∘ σ ∘ ρ) (n := j ∘ ρ) (a := b)
    ((h.trans r).term t) (r.term l) w).imp (lt_mark (x := b) (y := a ∘ σ ∘ ρ) w ((h.trans r).term v))

/-- Current flags are not consulted even by the path test. -/
theorem past {G : O H → E → Prop} {e : E}
    (q : ∀ a u, u < e → (F a u ↔ G a u)) : P.event T β F e = P.event T β G e := by
  have r : (fun a => ∀ u, u < e → F a u) = fun a => ∀ u, u < e → G a u := by
    funext a
    exact propext (forall_congr' fun u => forall_congr' (q a u))
  unfold event
  simp only [r]

def Runs (T : E → Fibre H K S) (β : E → Label H) (F : O H → E → Prop) :=
  ∀ e a, F a e ↔ (P.event T β F e).kept a

theorem taken (run : P.Runs T β F) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (fun e => (P.event T β F e).selected) = Taken P.D P.p P.A T β F := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  funext e x
  exact propext (or_congr Iff.rfl (exists_congr fun a => and_congr_left' (run e a).symm))

theorem unique {G : O H → E → Prop} (m : Stamped C) (f : P.Runs T β F) (g : P.Runs T β G)
    (k : Def V (up {C.code} mark) (fun z => F z.2 z.1))
    (l : Def V (up {C.code} mark) (fun z => G z.2 z.1)) : F = G := by
  have eq : ∀ e a, F a e ↔ G a e := by
    apply m.induction H ((k.iff l).all (bounded H))
    intro e ih a
    rw [f e a,g e a,P.past (G := G) (fun b u h => ih u h b)]
  exact funext fun a => funext fun e => propext (eq e a)

theorem assemble (run : P.Runs T β F)
    (small : Def V (up {C.code} mark) (fun z => F z.2 z.1))
    (inter : ∀ e, Nonempty (Set.Iio e) → ∀ x, (T e).member x ↔
      ∀ u, u < e → (P.event T β F u).selected x)
    (frozen : ∀ e x, (T e).member x → (T e).name x = ⊥ ∨
      ∃ j t, P.slots.atSlot x j t ∧ (T e).name x = ↑t) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (∀ e, (∃ a v, (T e).candidate P.D a v) → (T e).leastBad P.D (β e)) →
    ∃ (c : Carrier T) (R : Register C c P.slots β), R.kept = F ∧
      c.chosen = Taken P.D P.p P.A T β F ∧ c.chosen = fun e => (P.event T β F e).selected := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro l
  have eq := P.taken run
  obtain ⟨c,chosen⟩ := R5WChoose.merge P.h P.p T β F P.D (by rw [← eq]; exact inter)
  have sel := chosen.trans eq.symm
  have bit (a : O H) : Def V {C.code} (F a) := by
    apply small.comp (fun e => (e,a))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.const (mark a)
    obtain rfl : j = C.code := hj
    exact .inl rfl
  have floor : ∀ e x, c.chosen e x → β e ≤ (T e).name x := by
    rw [chosen]
    exact R5WChoose.floor P.h P.p T β F P.D l
  refine ⟨c,⟨F,bit,fun e x h => frozen _ _ (c.subset e x h),floor,?_⟩,rfl,chosen,sel⟩
  intro a g d ticket positive rep high e history _ current
  refine (run e a).mpr (((P.event T β F e).request ticket rep).mpr ⟨positive,history,?_⟩)
  intro j
  rw [sel] at current
  exact ⟨ (current j).1,(current j).2,high j⟩

#print axioms readable
#print axioms past
#print axioms unique
#print axioms assemble
end Inputs
end R5HighCuts
