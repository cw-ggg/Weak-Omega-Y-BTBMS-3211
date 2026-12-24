import R4ForestAlign
import R4ForestCut
import R4ForestFusion
import R4ForestK

/-! Propagation for one retained request, or an interval of constant initial name.
The proposed output may be a dummy sequence at a failed stage. Minimality is
required only in the presence of a candidate, which is proved by induction. -/
set_option autoImplicit false
namespace R4Forest
open Fusion
variable {H I R L K S P : Type} [LinearOrder H] [LinearOrder I] [OrderBot I]
  [LinearOrder K] [LinearOrder S] [LinearOrder P]
  {D : Tails I R} {T : Table R L K S} {a : L} {rank : R → P} {u v w : I → R}

/-- Only previously admissible sequences are tested for a first disagreement. -/
structure Priority (D : Tails I R) (rank : R → P) : Prop where
  inj : Function.Injective rank
  first : ∀ x y, D.admissible x → D.admissible y → ∀ i, x i ≠ y i →
    ∃ j, j ≤ i ∧ x j ≠ y j ∧ ∀ k, k < j → x k = y k

namespace Priority

theorem compose (p : Priority D rank) (uok : D.admissible u) (vok : D.admissible v)
    (uv : Improves rank u v) (vw : Improves rank v w) : Improves rank u w := by
  intro i equal
  have same : ∀ j, j < i → u j = v j := by
    intro j lt
    by_contra ne
    obtain ⟨k, le, diff, eq⟩ := p.first u v uok vok j ne
    have ki := lt_of_le_of_lt le lt
    have back := vw k fun l h => (eq l h).symm.trans (equal l (lt_trans h ki))
    rw [← equal k ki] at back
    exact diff (p.inj (le_antisymm (uv k eq) back))
  exact (uv i same).trans (vw i fun j lt => (same j lt).symm.trans (equal j lt))

end Priority

/-- Position-wise minimization among all extendible records. -/
structure Best (T : Table R L K S) (D : Tails I R) (rank : R → P) (a : L) (u : I → R) : Prop where
  valid : T.candidate D a u
  min : ∀ i t, T.bad D a t → (∀ j, j < i → T.key t < T.key (u j)) → rank (u i) ≤ rank t

namespace Best

theorem selected (best : Best T D rank a u)
    (sizeFirst : ∀ x y, rank x ≤ rank y → T.size x ≤ T.size y) (i : I) :
    T.selected D (u i) := by
  refine ⟨u, i, ?_, rfl, ?_⟩
  · rw [(best.valid.2.1 i).2]
    exact best.valid
  · rw [(best.valid.2.1 i).2]
    exact fun t bad lt => sizeFirst _ _ (best.min i t bad lt)

omit [LinearOrder S] in
theorem improves (best : Best T D rank a u) (cand : T.candidate D a v) : Improves rank u v := by
  intro i eq
  apply best.min
  · exact ⟨v ∘ D.shift i,
      ⟨D.closed cand.1 i, fun j => cand.2.1 _, cand.2.2.comp_strictMono (D.mono i)⟩,
      by simp only [Function.comp_apply, D.first]⟩
  · intro j lt
    rw [eq j lt]
    exact cand.2.2 lt

end Best

/-- No good output is assumed at any cell. The test is conditional on a witness. -/
structure Schedule (H I R L K S P : Type) [LinearOrder I] [OrderBot I] [LinearOrder K]
    [LinearOrder P] where
  table : H → Table R L K S
  D : Tails I R
  rank : R → P
  priority : Priority D rank
  label : L
  output : H → I → R
  choose : ∀ h, (∃ v, (table h).candidate D label v) → Best (table h) D rank label (output h)

namespace Schedule
variable (s : Schedule H I R L K S P)

def Good (h : H) : Prop := Best (s.table h) s.D s.rank s.label (s.output h) ∧
  ∀ g, g < h → Improves s.rank (s.output h) (s.output g)

def earlier (h : H) (g : Set.Iio h) := s.output g.val

/-- `prepare` receives prior comparisons only. The limit witness and the new
selection are absent from the hypotheses. `H` contains actual events only. -/
structure AtLimit (h : H) (next : I → I) where
  prepare : (∀ g t : Set.Iio h, g ≤ t → Improves s.rank (s.earlier h t) (s.earlier h g)) →
    History (s.earlier h) s.rank next
  limit : Limit (fun g : Set.Iio h => s.table g.val) (s.table h) (s.earlier h)
  realize : (∀ i, ∃! r, Graph (s.earlier h) i r) →
    ∃ v, s.D.admissible v ∧ ∀ i, Graph (s.earlier h) i (v i)

/-- The input cases on the well-ordered set of actual events. -/
inductive Event (h : H) : Prop where
  | first : (∀ g, ¬ g < h) → (∃ v, (s.table h).candidate s.D s.label v) → Event h
  | succ (g : H) : g < h → (∀ t, t < h → t ≤ g) →
      (Best (s.table g) s.D s.rank s.label (s.output g) →
        (s.table h).candidate s.D s.label (s.output g)) → Event h
  | limit (next : I → I) : AtLimit s h next → Event h

omit [LinearOrder S] in
theorem progress (h : H) (ev : s.Event h) (ih : ∀ g, g < h → s.Good g) : s.Good h := by
  cases ev with
  | first empty start => exact ⟨s.choose h start, fun g gh => (empty g gh).elim⟩
  | succ g gh last move =>
    obtain ⟨old, prior⟩ := ih g gh
    have cand := move old
    have best := s.choose h ⟨_, cand⟩
    have now := best.improves cand
    refine ⟨best, fun t th => ?_⟩
    rcases (last t th).eq_or_lt with rfl | tg
    · exact now
    exact s.priority.compose best.valid.1 cand.1 now (prior _ tg)
  | limit next data =>
    have hist := data.prepare (by
      intro g t gt
      rcases gt.eq_or_lt with rfl | lt
      · exact fun _ _ => le_rfl
      exact (ih t.val t.property).2 g.val lt)
    obtain ⟨v, cand, le⟩ := hist.fuse data.limit (fun g => (ih g.val g.property).1.valid)
      data.realize
    have best := s.choose h ⟨v, cand⟩
    exact ⟨best, fun g gh => s.priority.compose best.valid.1 cand.1 (best.improves cand)
      (le ⟨g, gh⟩)⟩

omit [LinearOrder S] in
/-- External version. For an internal event order use `progress` and induction
for the displayed `Good` predicate within the model. -/
theorem propagate [WellFoundedLT H] (events : ∀ h, s.Event h) (h : H) : s.Good h :=
  wellFounded_lt.induction h fun t => s.progress t (events t)

variable [LinearOrder L]

/-- A retained special request at a successor, using the full carrier. -/
theorem physical {g h : H} {b : L} (gh : g < h) (last : ∀ t, t < h → t ≤ g)
    (least : (s.table h).leastBad s.D b)
    (transfer : Best (s.table g) s.D s.rank s.label (s.output g) →
      (s.table h).Moved s.D s.label (s.output g))
    (data : Best (s.table g) s.D s.rank s.label (s.output g) → ∀ i,
      (s.table h).name (s.output g i) < s.label →
      Nonempty (Exit.Comparison (s.table h) s.D b s.label (s.output g i))) : s.Event h :=
  .succ g gh last fun old => Exit.special_physical (transfer old) least (data old)


omit [LinearOrder S] [LinearOrder L] in
/-- At a terminal empty row the retained label cannot be realized. -/
theorem terminal [WellFoundedLT H] (events : ∀ h, s.Event h) (h : H) (empty : L)
    (foreign : s.label ≠ empty)
    (spent : ∀ r, (s.table h).member r → (s.table h).name r = empty) : False := by
  obtain ⟨mem, eq⟩ := ((s.propagate events h).1.valid.2.1 ⊥)
  exact foreign (eq.symm.trans (spent _ mem))

omit [LinearOrder S] [LinearOrder L] in
/-- A genuine same-cut event may still reduce the carrier. -/
theorem identical {g h : H} (gh : g < h) (last : ∀ t, t < h → t ≤ g)
    (retained : Best (s.table g) s.D s.rank s.label (s.output g) →
      ∀ i, (s.table h).member (s.output g i))
    (same : ∀ r, (s.table h).member r → (s.table g).name r = (s.table h).name r ∧
      (s.table g).key r = (s.table h).key r) : s.Event h := by
  apply Event.succ g gh last
  intro best
  refine ⟨best.valid.1, ?_, ?_⟩
  · exact fun i => ⟨retained best i,
      (same _ (retained best i)).1.symm.trans (best.valid.2.1 i).2⟩
  · intro i j lt
    simp only [Function.comp_apply]
    rw [← (same _ (retained best j)).2, ← (same _ (retained best i)).2]
    exact best.valid.2.2 lt

end Schedule
#print axioms Best.selected
#print axioms Best.improves
#print axioms Schedule.physical
#print axioms Schedule.progress
#print axioms Schedule.propagate
#print axioms Schedule.terminal
end R4Forest
