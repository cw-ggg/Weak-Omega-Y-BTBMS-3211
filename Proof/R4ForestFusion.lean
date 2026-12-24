import R4ForestFiber
import Mathlib.Order.Nat

/-! Limit fusion on the ordered set of actual earlier events. The coordinate
order can be externally ill-founded. Induction is isolated for a single
predicate on that order. -/
set_option autoImplicit false
namespace R4Forest.Fusion
variable {H I R P : Type} [LinearOrder H] [LinearOrder I] [OrderBot I] [LinearOrder P]

/-- Stabilization of the prefix of length `k`. -/
def Fixed (d : H → I → R) (k : I) : Prop :=
  ∃ h, ∀ g, h ≤ g → ∀ j, j < k → d g j = d h j

/-- Bounded formula for the output graph. No choice of stages is involved. -/
def Graph (d : H → I → R) (i : I) (r : R) : Prop := ∃ h, ∀ g, h ≤ g → d g i = r

/-- At a stable earlier prefix, a later event can only decrease the next priority. -/
def Improves (rank : R → P) (v u : I → R) : Prop :=
  ∀ i, (∀ j, j < i → v j = u j) → rank (v i) ≤ rank (u i)

structure History (d : H → I → R) (rank : R → P) (next : I → I) : Prop where
  events : Nonempty H
  discrete : ∀ i j, j < next i ↔ j ≤ i
  unique : Function.Injective rank
  later : ∀ h g, h ≤ g → Improves rank (d g) (d h)
  min : ∀ i h, ∃ g, h ≤ g ∧ ∀ t, h ≤ t → rank (d g i) ≤ rank (d t i)
  induction : Fixed d ⊥ → (∀ i, Fixed d i → Fixed d (next i)) → ∀ i, Fixed d i

variable {d : H → I → R} {rank : R → P} {next : I → I}

theorem History.fixed (hist : History d rank next) : ∀ k, Fixed d k := by
  apply hist.induction
  · obtain ⟨h⟩ := hist.events
    exact ⟨h, fun _ _ _ lt => (not_lt_of_ge bot_le lt).elim⟩
  rintro i ⟨h, prior⟩
  obtain ⟨g, hg, low⟩ := hist.min i h
  refine ⟨g, ?_⟩
  intro t gt j hj
  have ht := hg.trans gt
  have agree : ∀ k, k < i → d t k = d g k := fun k lt =>
    (prior t ht k lt).trans (prior g hg k lt).symm
  rcases ((hist.discrete i j).1 hj).eq_or_lt with rfl | less
  · exact hist.unique (le_antisymm (hist.later g t gt _ agree) (low t ht))
  exact agree j less

/-- On ordinary naturals this induction and minimum principle are theorems. -/
theorem natHistory {e : H → Nat → R} [Nonempty H] [WellFoundedLT P]
    (inj : Function.Injective rank) (later : ∀ h g, h ≤ g → Improves rank (e g) (e h)) :
    History e rank Nat.succ where
  events := inferInstance
  discrete _ _ := Nat.lt_succ_iff
  unique := inj
  later := later
  min := by
    intro i h
    let S : Set P := {p | ∃ g, h ≤ g ∧ rank (e g i) = p}
    obtain ⟨_, ⟨g, hg, rfl⟩, least⟩ := wellFounded_lt.has_min S ⟨_, h, le_rfl, rfl⟩
    exact ⟨g, hg, fun t ht => not_lt.mp (least _ ⟨t, ht, rfl⟩)⟩
  induction base step := Nat.rec base step

omit [LinearOrder I] [OrderBot I] in
theorem graph_unique {i : I} {r s : R} (hr : Graph d i r) (hs : Graph d i s) : r = s := by
  obtain ⟨g, hg⟩ := hr
  obtain ⟨h, hh⟩ := hs
  exact (hg _ (le_max_left g h)).symm.trans (hh _ (le_max_right g h))

theorem History.total (hist : History d rank next) (i : I) : ∃! r, Graph d i r := by
  obtain ⟨h, stable⟩ := hist.fixed (next i)
  have g : Graph d i (d h i) := ⟨h, fun t ht => stable t ht i ((hist.discrete i i).2 le_rfl)⟩
  exact ⟨_, g, fun _ f => graph_unique f g⟩

variable {v : I → R}

theorem History.through (hist : History d rank next) (read : ∀ i, Graph d i (v i))
    (i : I) (g : H) : ∃ h, g ≤ h ∧ ∀ j, j ≤ i → d h j = v j := by
  obtain ⟨t, stable⟩ := hist.fixed (next i)
  refine ⟨max g t, le_max_left _ _, fun j le => ?_⟩
  have e : ∀ h, t ≤ h → d h j = d t j := fun h th => stable h th j ((hist.discrete i j).2 le)
  exact (e _ (le_max_right _ _)).trans (graph_unique ⟨t, e⟩ (read j))

theorem History.improves (hist : History d rank next) (read : ∀ i, Graph d i (v i))
    (g : H) : Improves rank v (d g) := by
  intro i agree
  obtain ⟨h, gh, eq⟩ := hist.through read i g
  rw [← eq i le_rfl]
  exact hist.later g h gh i fun j lt => (eq j lt.le).trans (agree j lt)

variable {L K S : Type} [LinearOrder K] {T : Table R L K S} {D : Tails I R}
  {stage : H → Table R L K S} {a : L}

/-- Full carrier at the limit, and eventual equality of the data read from a fixed row. -/
structure Limit (stage : H → Table R L K S) (T : Table R L K S) (d : H → I → R) where
  selected : H → R → Prop
  retained : ∀ g h, g ≤ h → ∀ i, selected g (d h i)
  member : ∀ r, (∀ g, selected g r) → T.member r
  row : ∀ r, T.member r → ∃ h, ∀ g, h ≤ g →
    (stage g).name r = T.name r ∧ (stage g).key r = T.key r

/-- No common stage for the entire fused sequence is postulated. -/
theorem History.candidate (hist : History d rank next) (lim : Limit stage T d)
    (old : ∀ h, (stage h).candidate D a (d h)) (read : ∀ i, Graph d i (v i))
    (legal : D.admissible v) : T.candidate D a v := by
  have mem : ∀ i, T.member (v i) := by
    intro i
    apply lim.member
    intro g
    obtain ⟨h, gh, eq⟩ := hist.through read i g
    rw [← eq i le_rfl]
    exact lim.retained g h gh i
  refine ⟨legal, ?_, ?_⟩
  · intro i
    obtain ⟨g, row⟩ := lim.row _ (mem i)
    obtain ⟨h, gh, eq⟩ := hist.through read i g
    exact ⟨mem i, by rw [← (row h gh).1, ← eq i le_rfl]; exact ((old h).2.1 i).2⟩
  · intro i j lt
    obtain ⟨g, u⟩ := lim.row _ (mem i)
    obtain ⟨t, w⟩ := lim.row _ (mem j)
    obtain ⟨h, late, eq⟩ := hist.through read j (max g t)
    change T.key (v j) < T.key (v i)
    rw [← (u h ((le_max_left _ _).trans late)).2, ← (w h ((le_max_right _ _).trans late)).2,
      ← eq j le_rfl, ← eq i lt.le]
    exact (old h).2.2 lt

/-- `realize` is the single output-graph separation obligation for the model.
The graph supplied to that operation is already known to be single-valued and total. -/
theorem History.fuse (hist : History d rank next) (lim : Limit stage T d)
    (old : ∀ h, (stage h).candidate D a (d h))
    (realize : (∀ i, ∃! r, Graph d i r) → ∃ v, D.admissible v ∧ ∀ i, Graph d i (v i)) :
    ∃ v, T.candidate D a v ∧ ∀ h, Improves rank v (d h) := by
  obtain ⟨v, legal, read⟩ := realize hist.total
  exact ⟨v, hist.candidate lim old read legal, hist.improves read⟩

/-- In the external full sequence space, only the unique graph values are read. -/
theorem History.fuse_full (hist : History d rank next) (lim : Limit stage T d)
    (old : ∀ h, (stage h).candidate D a (d h)) (full : ∀ e, D.admissible e) :
    ∃ v, T.candidate D a v ∧ ∀ h, Improves rank v (d h) := by
  apply hist.fuse lim old
  intro total
  exact ⟨fun i => Classical.choose (total i).exists, full _,
    fun i => Classical.choose_spec (total i).exists⟩

/-- A finite row only needs one event attaining the last consumed slot. The
predecessor and discreteness assumptions also allow internal finite lengths. -/
theorem final_cut [Nonempty H] {k : I} {cut : H → I}
    (finite : k = ⊥ ∨ ∃ i, ∀ j, j < k ↔ j ≤ i)
    (mono : Monotone cut) (bound : ∀ h, cut h ≤ k) (hit : ∀ i, i < k → ∃ h, i < cut h) :
    ∃ g, ∀ h, g ≤ h → cut h = k := by
  rcases finite with rfl | ⟨i, pred⟩
  · obtain ⟨g⟩ := ‹Nonempty H›
    exact ⟨g, fun h _ => le_antisymm (bound h) bot_le⟩
  obtain ⟨g, gt⟩ := hit i ((pred i).2 le_rfl)
  refine ⟨g, fun h gh => le_antisymm (bound h) (not_lt.mp ?_)⟩
  intro lt
  exact (not_le_of_gt gt) ((mono gh).trans ((pred _).1 lt))

#print axioms natHistory
#print axioms History.fixed
#print axioms History.total
#print axioms History.fuse
#print axioms History.fuse_full
#print axioms final_cut
end R4Forest.Fusion
