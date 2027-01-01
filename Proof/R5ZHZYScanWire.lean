import R5ZHZYScanVisible
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open R5WRegister R5WLogic R5WFreeze
namespace Plan
variable {X : Type} {Γ : Set (X → U)} {C : Events V E} {P : Plan H A E K S}

def unpack (H : HeadData V) (C : Events V E) (w : Bits V) (e : E) : Row H where
  keep a := ∃ y, Graph.Pair (part V) y (obj H (zero H)) (obj H a) ∧ w (C.code e) y
  take x := ∃ y, Graph.Pair (part V) y (obj H (HeadClock.next H (zero H))) x ∧ w (C.code e) y

theorem known {W : X → Bits V} (k : Known V Γ W) : Uniform C Γ (unpack H C ∘ W) := by
  constructor
  · intro Y Δ π j e a t v
    refine exOld H ?_
    intro Z Θ ρ l y r
    exact (pair_old_def (H := H) (z := y) (x := fun _ => obj H (zero H)) (y := obj H ∘ a ∘ ρ)
      r (Term.const _) (l.term v)).and (k (π ∘ ρ) (j.trans l) (C.code ∘ e ∘ ρ) y (l.term t) r)
  intro Y Δ π j e x t v
  refine exOld H ?_
  intro Z Θ ρ l y r
  exact (pair_old_def (H := H) (z := y) (x := fun _ => obj H (HeadClock.next H (zero H))) (y := x ∘ ρ)
    r (Term.const _) (l.term v)).and (k (π ∘ ρ) (j.trans l) (C.code ∘ e ∘ ρ) y (l.term t) r)


def wire (P : Plan H A E K S) (C : Events V E) : R5WLogic.Rule V := fun s i y =>
  ∃ e, C.code e = i ∧
    ((∃ a, Graph.Pair (part V) y (obj H (zero H)) (obj H a) ∧ (P.next (unpack H C s) e).keep a) ∨
     (∃ x, Graph.Pair (part V) y (obj H (HeadClock.next H (zero H))) x ∧ (P.next (unpack H C s) e).take x))

theorem low (data : TableData C P.raw) (names : BareRun.Named H)
    (adm : letI := numOrder H; letI := numBot (H := H) P.h; P.D.admissible = Admissible H) :
    Low V (P.wire C) := by
  intro Y Δ W k i x t v
  have s := known (H := H) (C := C) k
  have f := s.pull (Map.fst Δ C.code)
  unfold wire
  let D := fun z : Y × E => P.next (unpack H C (W z.1)) z.2
  refine ((Def.eq (Term.snd Δ C.code) (t.fst _)).and ((exOrd (P := fun z a =>
    Graph.Pair (part V) (x z.1) (obj H (zero H)) (obj H a) ∧ (D z).keep a) ?_).or
    (exOld H (P := fun z y => Graph.Pair (part V) (x z.1) (obj H (HeadClock.next H (zero H))) y ∧ (D z).take y) ?_))).ex C.cover
  · intro Z Θ π j a l
    exact (pair_old_def (H := H) (z := x ∘ Prod.fst ∘ π) (x := fun _ => obj H (zero H)) (y := obj H ∘ a)
      (j.term (v.fst _)) (Term.const _) l).and (flag_def data (f.pull j) names adm
        (e := Prod.snd ∘ π) (a := a) (j.term (Term.snd _ _)) l)
  intro Z Θ π j y r
  refine (pair_old_def (H := H) (z := x ∘ Prod.fst ∘ π)
    (x := fun _ => obj H (HeadClock.next H (zero H))) (y := y)
    (j.term (v.fst _)) (Term.const _) r).and ((init_def data (f.pull j) names adm
      (e := Prod.snd ∘ π) (x := y) (j.term (Term.snd _ _)) r).or (exOrd ?_))
  intro B Λ ρ m a l
  have w := f.pull (j.trans m)
  exact (flag_def data w names adm (e := Prod.snd ∘ π ∘ ρ) (a := a)
    ((j.trans m).term (Term.snd _ _)) l).and (hit_def data w names adm (e := Prod.snd ∘ π ∘ ρ)
      (a := a) (x := y ∘ ρ) ((j.trans m).term (Term.snd _ _)) (m.term r) l)

theorem unpack_view (g : U) : Visible C (unpack H C (view V g)) := by
  have t : Term {C.code} C.code := .inl rfl
  constructor
  · exact (known (H := H) (C := C) (W := fun _ => view V g) (Γ := {C.code}) (known_view (g := fun _ => g) (Term.const g))).keep
      Prod.fst (Map.fst {C.code} mark) Prod.fst Prod.snd (t.fst _) (Term.snd _ _)
  exact (known (H := H) (C := C) (W := fun _ => view V g) (Γ := {C.code}) (known_view (g := fun _ => g) (Term.const g))).take
    Prod.fst (Map.fst {C.code} old) Prod.fst Prod.snd (t.fst _) (Term.snd _ _)

theorem decode (stamp : Stamped C) (s : Bits V) (e : E)
    (valid : ∀ y, s (C.code e) y ↔ P.wire C (prior V s (C.code e)) (C.code e) y) :
    unpack H C s e = P.next (unpack H C s) e := by
  have eq (u : E) (h : C.code u = C.code e) : u = e := by
    rcases lt_trichotomy u e with l|q|l
    · have b := (stamp u e).mpr l
      rw [h] at b
      exact (irreflexive H _ b).elim
    · exact q
    have b := (stamp e u).mpr l
    rw [h] at b
    exact (irreflexive H _ b).elim
  have past (t : E) (l : t < e) : unpack H C (prior V s (C.code e)) t = unpack H C s t := by
    simp only [unpack,prior,(stamp _ _).mpr l,true_and]
  rw [← P.causal _ e past]
  have ne := (obj_inj H).ne (HeadClock.lt_next H (zero H)).ne
  refine congrArg₂ Row.mk (funext fun a => propext ?_) (funext fun x => propext ?_)
  · constructor
    · rintro ⟨y,q,t⟩
      obtain ⟨u,h,k⟩ := (valid y).mp t
      obtain rfl := eq u h
      rcases k with ⟨b,p,f⟩|⟨_,p,_⟩
      · exact obj_inj H (q.injective p).2 ▸ f
      exact (ne (q.injective p).1).elim
    intro b
    obtain ⟨y,p⟩ := Image.pair H.model (obj H (zero H)) (obj H a)
    exact ⟨y,p,(valid y).mpr ⟨e,rfl,.inl ⟨a,p,b⟩⟩⟩
  constructor
  · rintro ⟨y,q,t⟩
    obtain ⟨u,h,k⟩ := (valid y).mp t
    obtain rfl := eq u h
    rcases k with ⟨_,p,_⟩|⟨b,p,f⟩
    · exact (ne (p.injective q).1).elim
    exact (q.injective p).2 ▸ f
  intro b
  obtain ⟨y,p⟩ := Image.pair H.model (obj H (HeadClock.next H (zero H))) x
  exact ⟨y,p,(valid y).mpr ⟨e,rfl,.inr ⟨x,p,b⟩⟩⟩
end Plan
end
end R5ZHZYScan
