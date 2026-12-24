import R5WDescentPath

/-! Internal induction for the outputs of one issued request. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {i : ℕ} {ex : Bool} [LinearOrder E] {C : Events V E}

/-- Set membership of event stamps implements the strict order. -/
def Stamped (C : Events V E) : Prop := ∀ g t, Mem V (C.code g) (C.code t) ↔ g < t

theorem Stamped.induction (H : HeadData V) (m : Stamped C) {P : E → Prop}
    (p : Def V {C.code} P) (step : ∀ h, (∀ g, g < h → P g) → P h) : ∀ h, P h := by
  obtain ⟨b,sub,eq⟩ := p.neg.separate H C.bound (fun g => (C.cover _).mpr ⟨g,rfl⟩)
  intro h
  by_contra no
  obtain ⟨x,hx,mn⟩ := regular H b ⟨_,(eq _).mpr no⟩
  obtain ⟨t,rfl⟩ := (C.cover _).mp (sub _ hx)
  exact (eq t).mp hx (step t fun g gt => by
    by_contra bad
    exact mn _ ((m _ _).mpr gt) ((eq g).mpr bad))

theorem Stamped.before (H : HeadData V) (m : Stamped C) (h : E) :
    ∃ B : Events V (Set.Iio h), B.code = fun g => C.code g.val := by
  have test : Def V {C.code} (fun g => g < h) :=
    (Def.mem (.inl rfl : Term {C.code} C.code) (Term.const (C.code h))).congr fun g => m g h
  obtain ⟨b,sub,eq⟩ := test.separate H C.bound (fun g => (C.cover _).mpr ⟨g,rfl⟩)
  let c := fun g : Set.Iio h => C.code g.val
  refine ⟨⟨c,b,fun u => ⟨?_,?_⟩,?_⟩,rfl⟩
  · intro t
    obtain ⟨g,rfl⟩ := (C.cover _).mp (sub _ t)
    exact ⟨⟨g,(eq g).mp t⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    exact (eq _).mpr g.property
  · have t : Term {c} c := .inl rfl
    exact (Def.mem (Term.snd {c} c) (t.fst c)).neg.congr fun z =>
      (not_congr (m z.2.val z.1.val)).trans not_lt

variable {d : E → Num V → Old V}
theorem Readable.before (H : HeadData V) (m : Stamped C) (w : Readable C d) (h : E) :
    ∃ B : Events V (Set.Iio h), Readable B (fun g => d g.val) := by
  obtain ⟨B,eq⟩ := m.before H h
  refine ⟨B,?_⟩
  unfold Readable
  rw [eq]
  apply Eval.comp w (fun z : Set.Iio h × Num V => (z.1.val,z.2))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact Term.snd _ _
  obtain rfl : j = C.code := hj
  exact (show Term {fun g : Set.Iio h => C.code g.val} (fun g => C.code g.val) from .inl rfl).fst _

theorem valueCompare {f : Old V → O H} (a : Eval V {old} mark f)
    {x y : X → Old V} (u : Term Γ (old ∘ x)) (v : Term Γ (old ∘ y)) :
    Def V Γ (fun t => f (x t) < f (y t)) := by
  have get {z : X → Old V} (r : Term Γ (old ∘ z)) : Eval V Γ mark (f ∘ z) := by
    apply a.comp z
    rintro _ (e : _ = old)
    rw [e]; exact r
  refine Eval.bind (get u) (bounded H) (S := fun z => z.2 < f (y z.1)) ?_
  exact Eval.bind ((get v).fst mark) (bounded H)
    (S := fun z => z.1.2 < z.2) (Def.mem ((Term.snd Γ mark).fst mark) (Term.snd _ _))

theorem Ranking.compare (p : Ranking H) {x y : X → Old V}
    (u : Term Γ (old ∘ x)) (v : Term Γ (old ∘ y)) :
    Def V Γ (fun t => p.rank (x t) ≤ p.rank (y t)) := by
  have l := valueCompare p.sizeDef u v
  have r := valueCompare p.sizeDef v u
  exact (l.or (r.neg.and (valueCompare p.codeDef v u).neg)).congr fun t => by
    simp only [Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,not_lt]
    grind

theorem Readable.pair_def (w : Readable C d) (p : Ranking H) :
    letI := numOrder H
    Def V (up {C.code} C.code) (fun z => Improves p.rank (d z.1) (d z.2)) := by
  letI := numOrder H
  let Γ := up {C.code} C.code
  let Δ := up Γ (nat (V := V))
  let Θ := up Δ (nat (V := V))
  have t : Term {C.code} C.code := .inl rfl
  have jlt : Def V Θ (fun z => z.2 < z.1.2) :=
    Def.mem (Term.snd _ _) ((Term.snd _ _).fst _)
  have a : Eval V Δ old (fun z => d z.1.1 z.2) :=
    w.read (g := fun z : (E × E) × Num V => z.1.1) (n := Prod.snd)
      ((t.fst _).fst _) (Term.snd _ _)
  have b : Eval V Δ old (fun z => d z.1.2 z.2) :=
    w.read (g := fun z : (E × E) × Num V => z.1.2) (n := Prod.snd)
      ((Term.snd _ _).fst _) (Term.snd _ _)
  have eq : Def V Δ (fun z => d z.1.1 z.2 = d z.1.2 z.2) := b.bind (olds H) a
  have early : Def V Θ (fun z => d z.1.1.1 z.2 = d z.1.1.2 z.2) := by
    apply eq.comp (fun z : ((E × E) × Num V) × Num V => (z.1.1,z.2))
    rintro _ (rfl|⟨j,rfl⟩)
    · exact Term.snd _ _
    exact ((show Term Γ j.val from .inl j.property).fst _).fst _
  have le : Def V Δ (fun z => p.rank (d z.1.1 z.2) ≤ p.rank (d z.1.2 z.2)) := by
    refine a.bind (olds H) (S := fun z => p.rank z.2 ≤ p.rank (d z.1.1.2 z.1.2)) ?_
    refine (b.fst old).bind (olds H) (S := fun z => p.rank z.1.2 ≤ p.rank z.2) ?_
    exact p.compare (x := fun z : (((E × E) × Num V) × Old V) × Old V => z.1.2)
      (y := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)
  exact (((jlt.imp early).all (numbers H)).imp le).all (numbers H)

theorem Readable.improves_def (w : Readable C d) (p : Ranking H) :
    letI := numOrder H
    Def V {C.code} (fun h => ∀ g, g < h → Improves p.rank (d h) (d g)) := by
  letI := numOrder H
  have lt : Def V (up {C.code} C.code) (fun z => z.2 < z.1) := C.order.neg.congr fun _ => not_le
  exact (lt.imp (w.pair_def p)).all C.cover

/-- Only a pointwise limit of this particular column of old graphs needs
to return to the head. No closure is asked at isolated events. -/
def ClosedAtLimits (H : HeadData V) (d : E → Num V → Old V) : Prop :=
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    (∀ g, g < t → Admissible H (d g)) → ∀ v : Num V → Old V,
    (∀ i, Fusion.Graph (fun g : Set.Iio t => d g.val) i (v i)) → Admissible H v

theorem close_of_reals (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : R4ReverseRecursion.NoNewReals V) (m : Stamped C) (w : Readable C d) :
    ClosedAtLimits M.toHeadData d := by
  intro t _ _ _ v read
  obtain ⟨B,r⟩ := w.before M.toHeadData m t
  have total : ∀ j, ∃! x, Fusion.Graph (fun g : Set.Iio t => d g.val) j x :=
    fun j => ⟨v j,read j,fun _ h => graph_unique h (read j)⟩
  obtain ⟨u,ad,eq⟩ := r.realize M names closed total
  have e : u = v := funext fun j => graph_unique (eq j) (read j)
  exact e ▸ ad

/-- The success flag is a separate recorded bit. A candidate suffices for it,
and a set bit certifies the actual minimum. It is not assumed set anywhere. -/
theorem propagate (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (p : Ranking M.toHeadData)
    {A : Raw (Tests V)} (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (m : Stamped C) {L K S : Type} [LinearOrder K] :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (s : Schedule E (Num V) (Old V) L K S (Lex (O M.toHeadData × O M.toHeadData))),
    s.rank = p.rank → s.D.admissible = Admissible M.toHeadData → Readable C s.output →
    ClosedAtLimits M.toHeadData s.output →
    Def V {C.code} (fun t => ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ t, (∀ g, ¬g < t) → ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ g t, g < t → (∀ u, u < t → u ≤ g) →
      Best (s.table g) s.D s.rank s.label (s.output g) →
      (s.table t).candidate s.D s.label (s.output g)) →
    (∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → Best (s.table g) s.D s.rank s.label (s.output g)) →
      Nonempty (Limit (fun g : Set.Iio t => s.table g.val) (s.table t) (s.earlier t))) →
    ∀ t, s.Good t := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro s rank adm w closed bit start move limit
  have small : Def V {C.code} s.Good := by
    have prior := w.improves_def p
    rw [← rank] at prior
    exact (bit.and prior).congr fun t => and_congr
      ⟨s.choose t,fun b => ⟨_,b.valid⟩⟩ Iff.rfl
  apply m.induction H small
  intro t ih
  refine s.progress t ?_ ih
  by_cases e : ∀ g, ¬g < t
  · exact .first e (start t e)
  by_cases last : ∃ g, g < t ∧ ∀ u, u < t → u ≤ g
  · obtain ⟨g,gt,endAt⟩ := last
    exact .succ g gt endAt (move g t gt endAt)
  have many : ∀ g, g < t → ∃ u, g < u ∧ u < t := by
    intro g gt
    by_contra no
    exact last ⟨g,gt,fun u ut => le_of_not_gt fun l => no ⟨u,l,ut⟩⟩
  obtain ⟨g,gt⟩ := not_forall.mp e
  letI : Nonempty (Set.Iio t) := ⟨⟨g,not_not.mp gt⟩⟩
  obtain ⟨lim⟩ := limit t inferInstance many (fun u ut => (ih u ut).1)
  obtain ⟨B,r⟩ := w.before H m t
  refine .limit A.S ⟨?_,lim,?_⟩
  · rw [rank]
    exact r.history names p h
  intro total
  rw [adm]
  choose v read using fun i => (total i).exists
  exact ⟨v,closed t inferInstance many (fun g l => by
    rw [← adm]; exact (ih _ l).1.valid.1) v read,read⟩

#print axioms Stamped.induction
#print axioms Stamped.before
#print axioms Readable.before
#print axioms valueCompare
#print axioms Ranking.compare
#print axioms Readable.pair_def
#print axioms Readable.improves_def
#print axioms close_of_reals
#print axioms propagate
end R5WDescent
