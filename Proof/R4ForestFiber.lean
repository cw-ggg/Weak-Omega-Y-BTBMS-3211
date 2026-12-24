import Mathlib.Order.WellFounded

/-! Tails in the full carrier. `I` is the coordinate order and `admissible` restricts the
quantifiers on sequences. Neither the set of all functions nor external induction on `I`
is needed by the transfer. -/
set_option autoImplicit false
namespace R4Forest

variable {I R L K S : Type} [LinearOrder I] [OrderBot I] [LinearOrder L]
  [LinearOrder K] [LinearOrder S]

structure Tails (I R : Type) [LinearOrder I] [OrderBot I] where
  admissible : (I → R) → Prop
  shift : I → I → I
  first : ∀ i, shift i ⊥ = i
  mono : ∀ i, StrictMono (shift i)
  closed : ∀ {d}, admissible d → ∀ i, admissible (d ∘ shift i)

/-- A pool is the entire fibre in the preselection carrier. -/
structure Table (R L K S : Type) where
  member : R → Prop
  name : R → L
  key : R → K
  size : R → S

namespace Table
variable (T : Table R L K S) (D : Tails I R)

def candidate (a : L) (d : I → R) : Prop :=
  D.admissible d ∧ (∀ i, T.member (d i) ∧ T.name (d i) = a) ∧ StrictAnti (T.key ∘ d)

def bad (a : L) (t : R) : Prop := ∃ d, T.candidate D a d ∧ d ⊥ = t

def leastBad (b : L) : Prop := (∃ t, T.bad D b t) ∧ ∀ a t, T.bad D a t → b ≤ a

/-- First component of the tie order, at one selected position. A candidate must
be below all earlier records and have a full continuation in this same pool. -/
def selected (r : R) : Prop := ∃ e i, T.candidate D (T.name r) e ∧ e i = r ∧
  ∀ t, T.bad D (T.name r) t → (∀ j, j < i → T.key t < T.key (e j)) → T.size r ≤ T.size t

omit [LinearOrder L] in
theorem replacement {r t : R} (sel : T.selected D r) (key : T.key t < T.key r)
    (size : T.size t < T.size r) : ¬ T.bad D (T.name r) t := by
  obtain ⟨e, i, he, rfl, opt⟩ := sel
  intro bad
  exact (not_le_of_gt size) (opt t bad fun j h => lt_trans key (he.2.2 h))

/-- The post-cut facts about one old sequence. Minimum attainment is only for
its actual new names. No well-foundedness of record keys is assumed. -/
structure Moved (a : L) (d : I → R) : Prop where
  legal : D.admissible d
  inside : ∀ i, T.member (d i)
  desc : StrictAnti (T.key ∘ d)
  bound : ∀ i, T.name (d i) ≤ a
  names : Antitone (T.name ∘ d)
  attained : ∃ i, ∀ j, T.name (d i) ≤ T.name (d j)

variable {T D} {a b : L} {d : I → R}

omit [LinearOrder S] in
/-- The very same record at a minimum starts a whole bad tail. -/
theorem Moved.tail (m : T.Moved D a d) :
    ∃ i, (∀ j, T.name (d i) ≤ T.name (d j)) ∧ T.bad D (T.name (d i)) (d i) := by
  obtain ⟨i, low⟩ := m.attained
  refine ⟨i, low, d ∘ D.shift i, ⟨D.closed m.legal i, ?_, m.desc.comp_strictMono (D.mono i)⟩, ?_⟩
  · intro j
    have ge : i ≤ D.shift i j := (D.first i).symm.le.trans ((D.mono i).monotone bot_le)
    exact ⟨m.inside _, le_antisymm (m.names ge) (low _)⟩
  · simp only [Function.comp_apply, D.first]

omit [LinearOrder S] in
/-- Once a least bad fibre exists, no term of the moved sequence is below it. -/
theorem Moved.floor (m : T.Moved D a d) (least : T.leastBad D b) (j : I) :
    b ≤ T.name (d j) := by
  obtain ⟨i, low, bad⟩ := m.tail
  exact (least.2 _ _ bad).trans (low j)

omit [LinearOrder S] in
theorem Moved.initial (m : T.Moved D a d) (least : T.leastBad D b) :
    b ≤ a ∧ (b = a → T.candidate D b d) := by
  refine ⟨(m.floor least ⊥).trans (m.bound _), ?_⟩
  rintro rfl
  exact ⟨m.legal, fun j => ⟨m.inside j, le_antisymm (m.bound j) (m.floor least j)⟩, m.desc⟩

omit [LinearOrder S] in
/-- Apply the minimum principle to the one bounded predicate of bad names. -/
theorem Moved.start (m : T.Moved D a d)
    (minBad : (∃ l t, T.bad D l t) → ∃ b, T.leastBad D b) :
    ∃ b, T.leastBad D b ∧ b ≤ a ∧ (b = a → T.candidate D b d) := by
  obtain ⟨i, _, bad⟩ := m.tail
  obtain ⟨b, least⟩ := minBad ⟨_, _, bad⟩
  exact ⟨b, least, m.initial least⟩

/-- Only the record at an attained minimum needs a physical sender. -/
theorem Moved.special (m : T.Moved D a d) (least : T.leastBad D b)
    (sender : ∀ i, b ≤ T.name (d i) → T.name (d i) < a →
      ∃ r, T.selected D r ∧ T.name r = T.name (d i) ∧
        T.key (d i) < T.key r ∧ T.size (d i) < T.size r) : T.candidate D a d := by
  obtain ⟨i, low, bad⟩ := m.tail
  have ge : a ≤ T.name (d i) := by
    by_contra! h
    obtain ⟨r, sel, eq, key, size⟩ := sender i (least.2 _ _ bad) h
    exact replacement T D sel key size (eq.symm ▸ bad)
  exact ⟨m.legal, fun j => ⟨m.inside j, le_antisymm (m.bound j) (ge.trans (low j))⟩, m.desc⟩

#print axioms replacement
#print axioms Moved.tail
#print axioms Moved.start
#print axioms Moved.special
end Table
end R4Forest
