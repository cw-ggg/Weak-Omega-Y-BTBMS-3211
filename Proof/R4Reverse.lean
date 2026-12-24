import WeakWindow
import OneYTruth.Gap.Conventions

/-! Rank consequences of the paper's bounded forest presentation.  Semantic
    validity and the BTBMS cofinality lemma are explicit hypotheses. -/
set_option autoImplicit false
namespace R4Reverse
open WeakE OmegaY.PTO OmegaY.PTO.Gap OneY.PairPTO Ordinal

/-- The two exact semantic obligations in the original thin language. -/
def ValidOrder (i : Nat) (T : Declared.Order) : Prop :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true i V),
    IsStrictTotalOrder {x // Descent.inside (Thin.Eliminate.relation M.toHeadData) T.dom x}
      (fun x y => Thin.Eliminate.relation M.toHeadData T.rel x.val y.val) ∧
    Descent.OnDomain (Thin.Eliminate.relation M.toHeadData) (Reduct.Reals V) T.dom T.rel

theorem proves_of_valid {i : Nat} {T : Declared.Order} (h : ValidOrder i T) :
    Original.proves i T := by
  apply ACA.Second.complete
  intro U _ V D inh _ hyp
  obtain ⟨M⟩ := (Thin.model_iff (exhaust := true) (i := i) (V := V)).mp
    fun p a => (Thin.Defined.pure_valid inh (Thin.Sentences.first a)).mp (hyp p a)
  exact (Thin.Defined.pure_valid inh (Original.first T)).mpr
    ((Original.valid_wo M T).mpr (h V M))

abbrev Domain (T : Declared.Order) := {x // Descent.inside ACA.standard T.dom x}
def edge (T : Declared.Order) (x y : Domain T) := ACA.standard T.rel x.val y.val
abbrev AtMost (n : Nat) := {x : WeakE.Segment // prior x (layer n) ∨ x = layer n}

/-- A recursive order containing the closed layer and valid in all G_(n+2) models.
    Different layers may use unrelated order codes and unrelated embeddings. -/
structure Certificate (n : Nat) where
  T : Declared.Order
  valid : ValidOrder (n+1) T
  put : AtMost n → Domain T
  compare : ∀ x y, edge T (put x) (put y) ↔ prior x.val y.val

variable [IsWellOrder WeakE.Segment prior]

private theorem bound_at {n : Nat} (c : Certificate n) (x : AtMost n) :
    rank x.val < c.T.otp := by
  letI : IsWellOrder (Domain c.T) (edge c.T) := c.T.wo
  let R := Subrel prior (fun y => prior y x.val)
  let put := fun y : {y // prior y x.val} => c.put ⟨y.val,.inl (by
    rcases x.property with h|h
    · exact _root_.trans y.property h
    · exact (congrArg (prior y.val) h).mp y.property)⟩
  have go : ∀ a b, edge c.T (put a) (put b) ↔ R a b := fun _ _ => c.compare _ _
  have lt : ∀ y, edge c.T (put y) (c.put x) := fun y => (c.compare _ _).mpr y.property
  have inj : Function.Injective put := by
    intro a b e
    have m := (typein_le_typein prior (a := a.val) (b := b.val)).mpr (fun h => by
      have z := (go b a).mpr h
      rw [e] at z
      exact (lt_irrefl _ ((typein_lt_typein _).mpr z)))
    have p := (typein_le_typein prior (a := b.val) (b := a.val)).mpr (fun h => by
      have z := (go a b).mpr h
      rw [e] at z
      exact (lt_irrefl _ ((typein_lt_typein _).mpr z)))
    exact Subtype.ext ((typein prior).injective (le_antisymm m p))
  have less : type R ≤ typein (edge c.T) (c.put x) := by
    rw [← type_subrel]
    apply type_le_iff'.mpr
    exact ⟨⟨⟨fun y => ⟨put y,lt y⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩,
      fun {a b} => go a b⟩⟩
  exact ((type_subrel prior x.val).symm.trans_le less).trans_lt (typein_lt_type _ _)

theorem sandwich {n : Nat} (c : Certificate n) :
    rank (layer n) < Original.pto (n+1) ∧ Original.pto (n+1) ≤ b (n+4) ∧ b (n+4) < omegaType :=
  ⟨(bound_at c ⟨_,.inr rfl⟩).trans_le (Original.rank_le (proves_of_valid c.valid)),
    Original.upper (n+1), rho_lt (root (n+4))⟩

/-- A rank-preserving choice below the *actual* generated seed. -/
theorem embed_layer {n : Nat} (c : Certificate n) :
    ∃ f : AtMost n → OmegaY.Expansion.Dynamics.GeneratedExpr,
      (∀ x, rho (f x) = rank x.val ∧ Before (f x) (root (n+4))) ∧
      ∀ x y, Before (f x) (f y) ↔ prior x.val y.val := by
  have h (x : AtMost n) : rank x.val < b (n+4) :=
    ((bound_at c x).trans_le (Original.rank_le (proves_of_valid c.valid))).trans_le (sandwich c).2.1
  choose f eq using fun x => below (s := root (n+4)) (h x)
  refine ⟨f,fun x => ⟨(eq x).1,(before_iff _ _).mpr (eq x).2⟩,?_⟩
  intro x y
  rw [before_iff, ← OmegaY.PTO.rho_lt_iff, (eq x).1, (eq y).1]
  exact typein_lt_typein _

def Cofinal : Prop := ∀ x, prior x stack → ∃ n, prior x (layer n) ∨ x = layer n

theorem reverse (cover : ∀ n, Nonempty (Certificate n)) (cof : Cofinal) :
    rank stack ≤ omegaType := by
  apply le_of_forall_lt
  intro a h
  obtain ⟨x,rfl⟩ := typein_surj prior (h.trans (typein_lt_type prior stack))
  obtain ⟨n,p⟩ := cof x ((typein_lt_typein prior).mp h)
  obtain ⟨c⟩ := cover n
  exact ((bound_at c ⟨x,p⟩).trans_le (Original.rank_le (proves_of_valid c.valid))).trans
    (Original.strict_upper _)

theorem equality (cover : ∀ n, Nonempty (Certificate n)) (cof : Cofinal)
    (sim : ∀ D, 0 < D → Nonempty (Simulation D)) : rank stack = omegaType :=
  le_antisymm (reverse cover cof) (weak_window sim).1

abbrev BelowF := {x : WeakE.Segment // prior x stack}

/-- One rank-preserving map on the entire strict initial segment, with the
    simultaneous bounds for every layer containing a given point. -/
theorem uniform (cover : ∀ n, Nonempty (Certificate n)) (cof : Cofinal) :
    ∃ f : BelowF → OmegaY.Expansion.Dynamics.GeneratedExpr,
      (∀ x, rho (f x) = rank x.val) ∧
      (∀ x y, Before (f x) (f y) ↔ prior x.val y.val) ∧
      ∀ x n, (prior x.val (layer n) ∨ x.val = layer n) → Before (f x) (root (n+4)) := by
  choose f hf using fun x : BelowF => typein_surj Before
    (((typein_lt_typein prior).mpr x.property).trans_le (reverse cover cof))
  refine ⟨f,hf,fun x y => ?_,?_⟩
  · rw [← typein_lt_typein Before,hf,hf]
    exact typein_lt_typein prior
  intro x n h
  obtain ⟨c⟩ := cover n
  rw [← typein_lt_typein Before,hf]
  exact ((bound_at c ⟨x.val,h⟩).trans_le (Original.rank_le (proves_of_valid c.valid))).trans_le
    (sandwich c).2.1

/-- The node at exactly the rank of F[n] in the forward-and-reverse window. -/
theorem between_seeds {n : Nat} (c : Certificate n) (sim : Simulation n) :
    ∃ y : OmegaY.Expansion.Dynamics.GeneratedExpr, rho y = rank (layer n) ∧
      Before (root n) y ∧ Before y (root (n+4)) := by
  obtain ⟨f,h,_⟩ := embed_layer c
  let x : AtMost n := ⟨layer n,.inr rfl⟩
  exact ⟨f x, (h x).1, (typein_lt_typein Before).mp
    ((seed_bound sim).trans_eq (h x).1.symm), (h x).2⟩

theorem order_iso (cover : ∀ n, Nonempty (Certificate n)) (cof : Cofinal)
    (sim : ∀ D, 0 < D → Nonempty (Simulation D)) :
    Nonempty (Subrel prior (fun x => prior x stack) ≃r Before) :=
  type_eq.mp ((type_subrel prior stack).trans (equality cover cof sim))

#print axioms between_seeds
#print axioms uniform
#print axioms order_iso
#print axioms proves_of_valid
#print axioms sandwich
#print axioms embed_layer
#print axioms reverse
#print axioms equality
end R4Reverse
