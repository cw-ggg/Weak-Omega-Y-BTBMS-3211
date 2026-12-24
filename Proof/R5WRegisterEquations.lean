import R5WRegisterRule

/-! Restore the complete history in the equations. A mother under a
strictly smaller name needs no flag at or above the current issue. -/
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

def run (g : U) := Valid V P.rule P.grid.d P.grid.d g

theorem current (v : P.run g) (e : E) (s : Slot H) (x : Old V) :
    view V g (P.tick e s) x ↔
    P.rule (prior V (view V g) (P.tick e s)) (P.tick e s) x :=
  v _ (inside _ _) (.inl (inside _ _)) _

theorem base_prior (W : Bits V) (e : E) (s : Slot H) :
    P.base (prior V W (P.tick e s)) e = P.base W e := by
  dsimp only [base]
  congr 1
  funext x
  apply propext
  refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun l => ?_
  exact and_iff_right (P.chart.lt P.grid (.inl l))

theorem prep_eq (v : P.run g) (e : E) (x : Old V) :
    view V g (P.tick e (R5WClock.prepare H)) x ↔ P.initial (view V g) e x := by
  rw [P.current v]
  let i := P.tick e (R5WClock.prepare H)
  have q : P.initial (prior V (view V g) i) e x = P.initial (view V g) e x := by
    unfold initial i
    rw [P.base_prior]
  constructor
  · rintro ⟨u,(⟨a,b⟩|⟨a,_⟩|⟨j,a,_⟩)⟩
    · obtain rfl := (P.chart.one P.grid a).1
      exact q ▸ b
    · exact (WithTop.coe_ne_top (P.chart.one P.grid a).2.symm).elim
    exact ((prepare_lt j).ne (P.chart.one P.grid a).2.symm).elim
  exact fun b => ⟨e,.inl ⟨rfl,q.symm ▸ b⟩⟩

theorem merge_eq (v : P.run g) (e : E) (x : Old V) :
    view V g (P.tick e (R5WClock.merge H)) x ↔ P.picked (view V g) e x := by
  rw [P.current v]
  let i := P.tick e (R5WClock.merge H)
  have q : P.picked (prior V (view V g) i) e x = P.picked (view V g) e x := by
    unfold picked i
    rw [P.base_prior]
    apply propext
    refine or_congr (and_iff_right (P.chart.lt P.grid (.inr ⟨rfl,WithTop.coe_lt_top _⟩))) ?_
    exact exists_congr fun a => and_congr_left' (and_iff_right
      (P.chart.lt P.grid (.inr ⟨rfl,issue_lt a⟩)))
  constructor
  · rintro ⟨u,(⟨a,_⟩|⟨a,b⟩|⟨j,a,_⟩)⟩
    · exact (WithTop.coe_ne_top (P.chart.one P.grid a).2).elim
    · obtain rfl := (P.chart.one P.grid a).1
      exact q ▸ b
    exact ((issue_lt j).ne (P.chart.one P.grid a).2).elim
  exact fun b => ⟨e,.inr (.inl ⟨rfl,q.symm ▸ b⟩)⟩

theorem hit_bad_name {B : Fibre H K S} {b : Label H} {x : Old V}
    (h : P.hit B b x) : B.name x = b ∧ P.bad B x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have q := hit_bad P.h P.p B b x P.D h
  obtain ⟨d,m,rfl⟩ := q
  have a := (m.2.1 ⊥).2
  refine ⟨a,?_⟩
  unfold bad
  rw [a]
  exact ⟨d,m,rfl⟩

theorem mother_prior (W : Bits V) (e : E) (a : O H) (x : Old V) :
    P.mother (prior V W (P.tick e (issue a))) e a x ↔ P.mother W e a x := by
  unfold mother picked
  rw [P.base_prior]
  refine and_congr_left fun h => or_congr
    (and_iff_right (P.chart.lt P.grid (.inr ⟨rfl,prepare_lt a⟩))) ?_
  refine exists_congr fun b => and_congr_left fun t => ?_
  have eq : (P.raw e).name x = ↑b := (P.hit_bad_name t).1
  exact and_iff_right (P.chart.lt P.grid (.inr ⟨rfl,issue_strict
    (WithBot.coe_lt_coe.mp (eq ▸ h.1))⟩))

theorem kept_eq (v : P.run g) (e : E) (a : O H) :
    P.kept (view V g) a e ↔ P.accept (view V g) e a := by
  unfold kept
  rw [P.current v]
  let i := P.tick e (issue a)
  have q : P.accept (prior V (view V g) i) e a = P.accept (view V g) e a := by
    apply propext
    unfold accept i
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun u => forall_congr' fun l =>
        and_iff_right (P.chart.lt P.grid (.inl l))
    exact exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun x => forall_congr' fun _ => P.mother_prior ..
  constructor
  · rintro ⟨u,(⟨b,_⟩|⟨b,_⟩|⟨j,b,_,c⟩)⟩
    · exact ((prepare_lt a).ne (P.chart.one P.grid b).2).elim
    · exact ((issue_lt a).ne (P.chart.one P.grid b).2.symm).elim
    obtain ⟨rfl,s⟩ := P.chart.one P.grid b
    obtain rfl := issue_strict.injective s
    exact q ▸ c
  exact fun b => ⟨e,.inr (.inr ⟨a,rfl,rfl,q.symm ▸ b⟩)⟩

theorem inter (v : P.run g) (e : E) (ne : Nonempty (Set.Iio e)) (x : Old V) :
    (P.actual (view V g) e).member x ↔ ∀ u, u < e → P.picked (view V g) u x := by
  obtain ⟨⟨u,l⟩⟩ := ne
  have b : e ≠ P.first := (lt_of_le_of_lt (P.bottom u) l).ne'
  exact ⟨fun m t h => (P.merge_eq v t x).mp (m.1.2 t h),fun m =>
    ⟨⟨fun r => (b r).elim,fun t h => (P.merge_eq v t x).mpr (m t h)⟩,fun r => (b r).elim⟩⟩

/-- A flag decodes to a genuine request, with the same graph as any other
occurrence at this name. This includes the original issue in the bottom row. -/
theorem request (v : P.run g) (e : E) (a : O H) :
    P.kept (view V g) a e ↔ zero H < a ∧ (∀ u, u < e → P.kept (view V g) a u) ∧
      ∃ b d, Issued H a b ∧ Represents H b d ∧ ∀ i, P.mother (view V g) e a (d i) := by
  rw [P.kept_eq v]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b,t,m,h⟩
    choose d f u using fun i => m.2 _ (NatPlus.mem H i)
    exact ⟨b,d,t,⟨m,fun i y => ⟨fun q => (u i y q).symm,fun r => r ▸ f i⟩⟩,
      fun i => h i _ (f i)⟩
  rintro ⟨b,d,t,m,h⟩
  exact ⟨b,t,m.1,fun i x r => (m.2 i x).mp r ▸ h i⟩

theorem bottom_mem (W : Bits V) (x : Old V) :
    (P.actual W P.first).member x ↔ (P.raw P.first).member x ∧
      ((P.raw P.first).name x = ↑(zero H) ∨ ∃ a, P.kept W a P.first ∧ (P.raw P.first).name x = ↑a) :=
  ⟨fun m => ⟨m.1.1 rfl,m.2 rfl⟩,fun m =>
    ⟨⟨fun _ => m.1,fun u l => ((P.bottom u).not_gt l).elim⟩,fun _ => m.2⟩⟩

/-- Filtering other names cannot affect a greedy certificate. -/
theorem same_fibre (W : Bits V) (e : E) (a : Label H)
    (ok : e = P.first → a = ↑(zero H) ∨ ∃ b, P.kept W b e ∧ a = ↑b) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (P.base W e).bad P.D a = (P.actual W e).bad P.D a ∧
      P.hit (P.base W e) a = P.hit (P.actual W e) a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have b : (P.base W e).bad P.D a = (P.actual W e).bad P.D a := by
    funext x
    apply propext
    refine exists_congr fun d => and_congr_left' (and_congr_right fun _ => and_congr_left' ?_)
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨m,q⟩
      have eq : (P.raw e).name (d i) = a := q
      exact ⟨⟨m,fun r => eq.symm ▸ ok r⟩,q⟩
    exact fun m => ⟨m.1.1,m.2⟩
  refine ⟨b,?_⟩
  funext x
  unfold hit Occurs greedy BelowBad
  rw [b]
  rfl

theorem picked_bad (v : P.run g) {e : E} {x : Old V} (m : P.picked (view V g) e x) :
    P.bad (P.actual (view V g) e) x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rcases m with m|⟨a,r,m⟩
  · obtain ⟨t,b,_⟩ := (P.prep_eq v e x).mp m
    rw [(P.same_fibre _ _ _ (fun l => .inl (b l))).2] at t
    exact (P.hit_bad_name t).2
  rw [(P.same_fibre _ _ _ (fun _ => .inr ⟨a,r,rfl⟩)).2] at m
  exact (P.hit_bad_name m).2

end Setup
end
end R5WRegister
