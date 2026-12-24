import Mathlib.Data.List.Chain
import Mathlib.Order.Monotone.Basic

/-! Threshold routes through rows of heads. Row order matters only for the greedy search. -/
set_option autoImplicit false
namespace ThresholdRoute

structure Head (B : Type*) where
  parent : Nat
  boundary : B

structure Graph (B : Type*) where
  row : Nat → List (Head B)
  earlier : ∀ {i a}, a ∈ row i → a.parent < i

variable {B : Type*} [LinearOrder B] {G H : Graph B} {q r : B} {i j p x c : Nat}

/-- Zero steps are allowed for repeated parents and for the tail of a one-step route. -/
inductive Path (G : Graph B) (q : B) : Nat → Nat → Prop
  | nil (i : Nat) : Path G q i i
  | cons {i p : Nat} {a : Head B} (mem : a ∈ G.row i) (ok : q ≤ a.boundary) (tail : Path G q a.parent p) :
      Path G q i p

/-- A covering route is nonempty. -/
def Route (G : Graph B) (q : B) (i p : Nat) : Prop := p < i ∧ Path G q i p

theorem Path.le (h : Path G q i p) : p ≤ i := by
  induction h with
  | nil => exact le_rfl
  | cons mem _ _ ih => exact (ih.trans_lt (G.earlier mem)).le

theorem Path.trans (h : Path G q i j) (t : Path G q j p) : Path G q i p := by
  induction h with
  | nil => exact t
  | cons m b _ ih => exact .cons m b (ih t)

theorem Path.weaken (h : Path G q i p) (le : r ≤ q) : Path G r i p := by
  induction h with
  | nil => exact .nil _
  | cons m b _ ih => exact .cons m (le.trans b) ih

theorem Route.weaken (h : Route G q i p) (le : r ≤ q) : Route G r i p :=
  ⟨h.1, h.2.weaken le⟩

theorem Route.uncons (h : Route G q i p) :
    ∃ a ∈ G.row i, q ≤ a.boundary ∧ Path G q a.parent p := by
  obtain ⟨lt, path⟩ := h
  cases path with
  | nil => exact (lt_irrefl _ lt).elim
  | cons m b t => exact ⟨_, m, b, t⟩

theorem Path.keep (h : Path G q i p) (same : ∀ j, j < x → G.row j = H.row j)
    (hi : i < x) : Path H q i p := by
  induction h with
  | nil => exact .nil _
  | @cons i p a m b _ ih =>
    exact .cons (a := a) (by rwa [← same i hi]) b (ih ((G.earlier m).trans hi))

/-- Weak monotonicity suffices. The path is queried at the earlier head's own boundary. -/
def Adj (G : Graph B) (a b : Head B) : Prop :=
  a.boundary ≤ b.boundary ∧ Path G a.boundary a.parent b.parent

def ConditionA (G : Graph B) : Prop := ∀ i, (G.row i).IsChain (Adj G)

theorem ConditionA.pairwise (ha : ConditionA G) (i : Nat) : (G.row i).Pairwise (Adj G) := by
  letI : Trans (Adj G) (Adj G) (Adj G) :=
    ⟨fun h k => ⟨h.1.trans k.1, h.2.trans (k.2.weaken h.1)⟩⟩
  exact (ha i).pairwise

def first (G : Graph B) (q : B) (i : Nat) : Option (Head B) :=
  (G.row i).find? fun a => decide (q ≤ a.boundary)

theorem first_iff {a : Head B} : first G q i = some a ↔ q ≤ a.boundary ∧
    ∃ P S, G.row i = P ++ a :: S ∧ ∀ b ∈ P, b.boundary < q := by
  simp [first, List.find?_eq_some_iff_append]

/-- The greedy head has a path to the requested target, even if the given route
uses a different occurrence or a later parent. -/
theorem Route.first_tail (h : Route G q i p) (ha : ConditionA G) :
    ∃ a, first G q i = some a ∧ Path G q a.parent p := by
  obtain ⟨b, m, ok, tail⟩ := h.uncons
  cases hf : first G q i with
  | none => exact (List.find?_eq_none.mp hf b m (decide_eq_true ok)).elim
  | some a =>
    refine ⟨a, rfl, ?_⟩
    obtain ⟨qa, P, S, eq, before⟩ := first_iff.mp hf
    rw [eq] at m
    rcases List.mem_append.mp m with m | m
    · exact (not_lt.mpr ok (before _ m)).elim
    rcases List.mem_cons.mp m with rfl | m
    · exact tail
    have pw := ha.pairwise i
    rw [eq] at pw
    have adj := (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 _ m
    exact (adj.2.weaken qa).trans tail

inductive Greedy (G : Graph B) (q : B) : Nat → Nat → Prop
  | stop (i : Nat) : Greedy G q i i
  | step {i p : Nat} {a : Head B} (pick : first G q i = some a) (tail : Greedy G q a.parent p) : Greedy G q i p

theorem Path.greedy (h : Path G q i p) (ha : ConditionA G) : Greedy G q i p := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases h.le.eq_or_lt with rfl | lt
    · exact .stop _
    obtain ⟨a, pick, tail⟩ := Route.first_tail ⟨lt, h⟩ ha
    exact .step pick (ih a.parent (G.earlier (List.mem_of_find?_eq_some pick)) tail)

/-- Replacing the first control head by a lower boundary at the same parent
preserves any lower threshold met by this boundary. Extra heads are harmless. -/
theorem Route.rewrite (h : Route G q x p) (ha : ConditionA G) {a : Head B} {P S : List (Head B)}
    {δ : B} (old : G.row x = P ++ a :: S) (ok : q ≤ a.boundary)
    (same : ∀ i, i < x → G.row i = H.row i) (kept : P ⊆ H.row x)
    (last : ⟨a.parent, δ⟩ ∈ H.row x) (low : q ≤ δ) : Route H q x p := by
  obtain ⟨b, m, qb, tail⟩ := h.uncons
  have rest := tail.keep same (G.earlier m)
  refine ⟨h.1, ?_⟩
  rw [old] at m
  rcases List.mem_append.mp m with m | m
  · exact .cons (kept m) qb rest
  refine .cons last low ?_
  rcases List.mem_cons.mp m with rfl | m
  · exact rest
  have pw := ha.pairwise x
  rw [old] at pw
  have adj := (List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1).1 _ m
  have earlier := H.earlier last
  exact ((adj.2.weaken ok).keep same earlier).trans rest

/-- A shell strictly below the control threshold exposes the donor's first
qualifying head. Its parent decreases and still reaches the cut. -/
theorem Route.advance {y : Nat} (h : Route G q y c) (ha : ConditionA G)
    (yx : y < x) {Q : List (Head B)} {δ : B} (small : ∀ a ∈ Q, a.boundary < q)
    (dq : δ < q) (same : ∀ i, i < x → G.row i = H.row i)
    (join : H.row x = Q ++ (G.row y).filter fun a => decide (δ < a.boundary)) :
    ∃ a, first H q x = some a ∧ a.parent < y ∧ Path H q a.parent c := by
  obtain ⟨a, pick, tail⟩ := h.first_tail ha
  have ay := G.earlier (List.mem_of_find?_eq_some pick)
  refine ⟨a, ?_, ay, tail.keep same (ay.trans yx)⟩
  have skip : Q.find? (fun a => decide (q ≤ a.boundary)) = none :=
    List.find?_eq_none.mpr fun a m h => (small a m).not_ge (of_decide_eq_true h)
  rw [first, join, List.find?_append, skip, List.find?_filter]
  have eq : (fun a : Head B => decide (decide (δ < a.boundary) = true ∧
      decide (q ≤ a.boundary) = true)) = (fun a => decide (q ≤ a.boundary)) := by
    funext a
    by_cases t : q ≤ a.boundary
    · simp [t, dq.trans_le t]
    · simp [t]
  rw [eq]
  exact pick

/-- Column action of copy `b`, including the cut itself. -/
def shift (c x b i : Nat) : Nat := if i < c then i else i + b * (x - c)

@[simp] theorem shift_zero (c x i : Nat) : shift c x 0 i = i := by simp [shift]

theorem shift_mono (c x b : Nat) : StrictMono (shift c x b) := by
  intro i j lt
  unfold shift
  split <;> split <;> omega

theorem shift_seam (lt : c < x) (b : Nat) : shift c x (b+1) c = shift c x b x := by
  rw [shift, shift, if_neg (lt_irrefl _), if_neg lt.not_gt, Nat.add_mul, Nat.one_mul]
  omega

/-- Local facts about the expanded rows. In `G` the terminal row `x` is the
prepared shell, with the bare control omitted. `H` contains `n` copied blocks.
Nothing here assumes that a route has been preserved. -/
structure Copies (G H : Graph B) (c x n : Nat) (δ : B) (f : Nat → B → B) : Prop where
  kept : ∀ i, i < x → G.row i = H.row i
  last : ⟨c, δ⟩ ∈ G.row x
  mono : ∀ b, Monotone (f b)
  rise : ∀ b, b < n → δ ≤ f b δ
  copy : ∀ {b i a}, b ≤ n → c < i → i ≤ x → (i = x → b < n) → a ∈ G.row i →
    ⟨shift c x b a.parent, f b a.boundary⟩ ∈ H.row (shift c x b i)
  donor : ∀ {b a}, b < n → a ∈ G.row c → δ < a.boundary → a ∈ H.row (shift c x b x)

variable {b n : Nat} {δ : B} {f : Nat → B → B}

theorem Copies.inherit_route (cp : Copies G H c x n δ f) (h : Route G q c p)
    (hb : b ≤ n) : Route H q (shift c x b c) p := by
  have cx : c < x := G.earlier cp.last
  refine ⟨h.1.trans_le (by simp [shift]), ?_⟩
  induction b with
  | zero => rw [shift_zero]; exact h.2.keep cp.kept cx
  | succ b ih =>
    rw [shift_seam cx]
    rcases le_or_gt q (f b δ) with lo | hi
    · exact .cons (cp.copy (Nat.le_of_succ_le hb) cx le_rfl (fun _ => hb) cp.last)
        lo (ih (Nat.le_of_succ_le hb))
    · obtain ⟨a, m, ok, tail⟩ := h.uncons
      have above := (lt_of_le_of_lt (cp.rise b hb) hi).trans_le ok
      exact .cons (cp.donor hb m above) ok (tail.keep cp.kept ((G.earlier m).trans cx))

/-- Only the threshold of a route ending strictly left of the cut must be
fixed. This covers direct crossings, visits to the cut, and termination there. -/
theorem Copies.transport (cp : Copies G H c x n δ f) (h : Route G q i p)
    (hb : b ≤ n) (hi : i ≤ x) (endpt : i = x → b < n) (support : p < c → f b q = q) :
    Route H (f b q) (shift c x b i) (shift c x b p) := by
  refine ⟨shift_mono c x b h.1, ?_⟩
  have path := h.2
  clear h
  induction path with
  | nil => exact .nil _
  | @cons i p a m ok tail ih =>
    have ai := G.earlier m
    have ax := ai.trans_le hi
    rcases lt_or_ge c i with right | left
    · exact .cons (cp.copy hb right hi endpt m) (cp.mono b ok)
        (ih ax.le (fun eq => (ax.ne eq).elim) support)
    have pc := (tail.le.trans_lt ai).trans_le left
    rw [support pc, show shift c x b p = p from if_pos pc]
    rcases left.eq_or_lt with rfl | ic
    · exact (cp.inherit_route ⟨pc, .cons m ok tail⟩ hb).2
    · rw [show shift c x b i = i from if_pos ic]
      have cx : c < x := G.earlier cp.last
      exact (Path.cons m ok tail).keep cp.kept (ic.trans cx)

end ThresholdRoute

#print axioms ThresholdRoute.ConditionA.pairwise
#print axioms ThresholdRoute.Route.first_tail
#print axioms ThresholdRoute.Path.greedy
#print axioms ThresholdRoute.Route.rewrite
#print axioms ThresholdRoute.Route.advance
#print axioms ThresholdRoute.Copies.inherit_route
#print axioms ThresholdRoute.Copies.transport
