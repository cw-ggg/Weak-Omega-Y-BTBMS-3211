import R5WRegisterEquations

/-! Recover the selected carrier and an actual register, including at the first cut. -/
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
namespace Setup
variable (P : Setup C H n K S) {W : Bits V} {g : U}

def least (W : Bits V) (β : E → Label H) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  ∀ e, (∃ a d, (P.actual W e).candidate P.D a d) → (P.actual W e).leastBad P.D (β e)

variable {β : E → Label H}

/-- The least bad bottom fibre must be the seed. Every other active
bottom fibre has an already selected mother with a smaller bad name. -/
theorem seed (v : P.run g) {a : Label H} :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (P.actual (view V g) P.first).leastBad P.D a → a = ↑(zero H) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rintro ⟨⟨_,d,c,_⟩,mn⟩
  obtain ⟨m,t⟩ := c.2.1 ⊥
  rcases m.2 rfl with r|⟨b,w,r⟩
  · exact t.symm.trans r
  obtain rfl : a = ↑b := t.symm.trans r
  obtain ⟨_,_,_,f,_,_,y⟩ := (P.request v _ _).mp w
  have l := y ⊥
  exact ((mn _ _ (P.picked_bad v l.1)).not_gt l.2.1).elim

theorem prep_hit (v : P.run g) (b : P.least (view V g) β) (e : E) (x : Old V) :
    view V g (P.tick e (R5WClock.prepare H)) x ↔ P.hit (P.actual (view V g) e) (β e) x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rw [P.prep_eq v]
  let W := view V g
  constructor
  · rintro ⟨t,z,q⟩
    have l := P.same_fibre W e ((P.raw e).name x) (fun h => .inl (z h))
    rw [l.2] at t
    obtain ⟨d,m,k⟩ := (P.hit_bad_name t).2
    have least := b e ⟨_,_,m⟩
    have eq : β e = (P.raw e).name x := by
      by_cases first : e = P.first
      · subst e
        exact (P.seed v least).trans (z rfl).symm
      refine le_antisymm (least.2 _ x ⟨_,m,k⟩) ?_
      obtain ⟨y,u,c,rfl⟩ := least.1
      have name : (P.raw e).name (u ⊥) = β e := (c.2.1 ⊥).2
      rw [← name]
      refine q first _ ?_
      unfold bad
      rw [(P.same_fibre W e _ (fun h => (first h).elim)).1]
      change (P.actual W e).bad P.D ((P.raw e).name (u ⊥)) (u ⊥)
      rw [name]
      exact ⟨u,c,rfl⟩
    rw [eq]
    exact t
  intro t
  obtain ⟨q,d,m,k⟩ := P.hit_bad_name t
  have name : (P.raw e).name x = β e := q
  have least := b e ⟨_,_,m⟩
  have atZero (l : e = P.first) : β e = ↑(zero H) := by
    subst e
    exact P.seed v least
  refine ⟨?_,fun l => name.trans (atZero l),fun h y a => ?_⟩
  · rw [name,(P.same_fibre W e (β e) (fun l => .inl (atZero l))).2]
    exact t
  rw [name]
  unfold bad at a
  rw [(P.same_fibre W e _ (fun l => (h l).elim)).1] at a
  exact least.2 _ _ a

theorem taken (v : P.run g) (b : P.least (view V g) β) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    P.picked (view V g) = Taken P.D P.p P.A (P.actual (view V g)) β (P.kept (view V g)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  funext e x
  apply propext
  refine or_congr (P.prep_hit v b e x) (exists_congr fun a => and_congr_right fun h => ?_)
  exact iff_of_eq (congrFun (P.same_fibre _ e ↑a (fun _ => .inr ⟨a,h,rfl⟩)).2 x)

/-- Frozen support is only needed on surviving records. -/
def Frozen (W : Bits V) := ∀ e x, (P.actual W e).member x →
  (P.raw e).name x = ⊥ ∨ ∃ j t, P.slots.atSlot x j t ∧ (P.raw e).name x = ↑t

theorem carrier (v : P.run g) (b : P.least (view V g) β) (f : P.Frozen (view V g)) :
    ∃ c : Carrier (P.actual (view V g)), c.chosen = P.picked (view V g) ∧
    ∃ R : Register C c P.slots β, R.kept = P.kept (view V g) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  let W := view V g
  have law := P.taken v b
  obtain ⟨c,eq⟩ := R5WChoose.merge P.h P.p (P.actual W) β (P.kept W) P.D (by
    rw [← law]
    exact P.inter v)
  have same : c.chosen = P.picked W := eq.trans law.symm
  have small (a : O H) : Def V {C.code} (P.kept W a) := by
    apply (P.flags g).comp (fun e => (e,a))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.const (mark a)
    obtain rfl : j = C.code := hj
    exact .inl rfl
  have floor : ∀ e x, c.chosen e x → β e ≤ (P.actual W e).name x := by
    rw [eq]
    exact R5WChoose.floor P.h P.p _ _ _ P.D b
  refine ⟨c,same,⟨P.kept W,small,fun e x h => f _ _ (c.subset e x h),floor,?_⟩,rfl⟩
  intro a y d issued pos rep high e prev _ picked
  refine (P.request v e a).mpr ⟨pos,prev,y,d,issued,rep,fun i => ?_⟩
  exact ⟨same ▸ (picked i).1,(picked i).2,high i⟩

/-- Both implications of the local retention rule hold, even at limit cuts. -/
theorem retain (v : P.run g) (e : E) {a : O H} {y : Old V} {d : Num V → Old V}
    (t : Issued H a y) (r : Represents H y d) :
    P.kept (view V g) a e ↔ zero H < a ∧ (∀ u, u < e → P.kept (view V g) a u) ∧
      ∀ i, P.mother (view V g) e a (d i) := by
  rw [P.request v]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,fun h => ⟨_,_,t,r,h⟩⟩
  rintro ⟨_,u,a,b,h⟩ i
  obtain rfl := issued_unique t a
  have eq := (b.2 i _).mp ((r.2 i _).mpr rfl)
  rw [← eq]
  exact h i

end Setup
end
end R5WRegister
