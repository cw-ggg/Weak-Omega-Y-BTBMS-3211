import R5WArrivalsFlag
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : E}

def SeenAt (P : Setup C H n K S) (g : U) (e : E) := ∀ b, Window b (P.picked (view V g) e)

theorem seen_def (P : Setup C H n K S) (g : U) : BoundedDef.Def V {C.code} (SeenAt P g) := by
  have t : BoundedDef.Term {C.code} C.code := .inl rfl
  refine HullTriangle.allOld H ?_
  intro Y Δ π m b d
  refine HullTriangle.exOld H ?_
  intro Z Θ ρ k s u
  refine HullTriangle.allOld H ?_
  intro W Λ σ l x a
  exact (BoundedDef.Def.mem a ((k.trans l).term d)).imp ((BoundedDef.Def.mem a (l.term u)).iff
    (P.picked_def (known_view (.const g)) (e := π ∘ ρ ∘ σ) (x := x) ((m.trans (k.trans l)).term t) a))

def LimitAt (P : Setup C H n K S) (g : U) (t : E) :=
  Nonempty (Set.Iio t) → (∀ u, u < t → ∃ w, u < w ∧ w < t) →
  ¬ Wide H C t → ∀ b, Window b (P.actual (view V g) t).member

theorem through (run : P.run g) (clock : Stamped C) (f : P.Frozen (view V g))
    (stock : Test M.toHeadData {old} (P.raw P.first).member) (t : E)
    (raw : ∀ u, u ≤ t → Inputs M P u) (atLimit : ∀ u, u ≤ t → LimitAt P g u) : SeenAt P g t := by
  let H := M.toHeadData
  have test := (C.le (g := id) (h := fun _ => t) (show BoundedDef.Term {C.code} C.code from .inl rfl) (.const _)).imp (seen_def P g)
  suffices all : ∀ u, u ≤ t → SeenAt P g u from all t le_rfl
  apply clock.induction H test
  intro u ih bound
  have mem : Test H {old} (P.base (view V g) u).member := by
    by_cases a : u = P.first
    · subst u
      exact stock.congr fun x => ⟨fun m => ⟨fun _ => m,fun i l => ((P.bottom i).not_gt l).elim⟩,
        fun m => m.1 rfl⟩
    have ne : Nonempty (Set.Iio u) := ⟨⟨P.first,(P.bottom u).lt_of_ne (Ne.symm a)⟩⟩
    have d : BoundedDef.Def V {old} (P.base (view V g) u).member := by
      have r := (P.test (Γ := {old (V := V)}) (W := fun _ => view V g)
        (known_view (.const g)) (e := fun _ => u) (.const _)).mem
      apply r.comp (fun z : Old V => (z,z))
      rintro _ (rfl|⟨⟨i,h⟩,rfl⟩)
      · exact .inl rfl
      obtain rfl : i = old := h
      exact .inl rfl
    refine Test.unary d ?_
    intro b
    have lim (m : ∀ i, i < u → ∃ j, i < j ∧ j < u) (w : ¬ Wide H C u) :
        Window b (fun x => ∀ i, i < u → P.picked (view V g) i x) := by
      obtain ⟨s,h⟩ := atLimit _ bound ne m w b
      exact ⟨s,fun x l => (h _ l).trans (P.inter run _ ne _)⟩
    obtain ⟨s,h⟩ := R5WRegister.window M P run u a b
      (fun i l => ih _ l (l.le.trans bound) b) lim
    exact ⟨s,fun x l => (h _ l).trans (and_iff_left (fun h => (a h).elim))⟩
  exact (picked run clock f (raw _ bound) mem).window

theorem incoming {u : E} (q : Inputs M P u) (r : Inputs M P e) (seen : SeenAt P g u)
    (a : Label M.toHeadData) (b : Old V) : Window b (R5WLimits.Incoming P g u e a) := by
  have w : Test M.toHeadData {old} (P.picked (view V g) u) := Test.unary
    (P.picked_def (known_view (.const g)) (e := fun _ => u) (x := id) (.const _) (.inl rfl)) seen
  exact (w.and ((q.fixed a).neg.and (r.fixed a))).window b
end R5WArrivals
