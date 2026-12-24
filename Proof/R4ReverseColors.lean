import WordPrice
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic

/-! A normalized row over m ordered colour intervals occupies exactly m
coordinates, regardless of its length. The last lemma connects the grouped
comparison directly to the two-cursor scan. -/
set_option autoImplicit false
namespace R4ReverseColors
open WordPrice

variable {C : Type} [LinearOrder C] {m : Nat}

/-- Keep empty intervals, in descending order of their indices. -/
noncomputable def groups (j : C → Fin m) (w : List C) : Nat → List (List C)
  | 0 => []
  | k+1 => w.filter (fun c => decide ((j c).val = k)) :: groups j w k

/-- A coordinate retains the original order of its colours. -/
theorem group_shape (j : C → Fin m) (w : List C) (k : Nat) (d : Desc w) :
    (groups j w k).length = k ∧ ∀ u ∈ groups j w k,
      Desc u ∧ ∃ i < k, ∀ c ∈ u, (j c).val = i := by
  induction k with
  | zero => simp [groups]
  | succ k ih =>
    rw [groups, List.length_cons, ih.1]
    refine ⟨rfl, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact ⟨List.Pairwise.filter _ d, k, Nat.lt_succ_self _,
        fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2⟩
    · obtain ⟨hd, i, hi, e⟩ := ih.2 u h
      exact ⟨hd, i, Nat.lt_succ_of_lt hi, e⟩

private theorem prepend (j : C → Fin m) (k : Nat) {u v : List C}
    (lt : groups j u k < groups j v k) (c : C) :
    groups j (c :: u) k < groups j (c :: v) k := by
  induction k with
  | zero => exact (lt_irrefl _ lt).elim
  | succ k ih =>
    rw [groups, groups, List.cons_lt_cons_iff] at lt
    rw [groups, groups, List.filter_cons, List.filter_cons, List.cons_lt_cons_iff]
    split
    · exact lt.imp List.cons_lt_cons_self.mpr (fun h => ⟨congrArg _ h.1, ih h.2⟩)
    · exact lt.imp id (fun h => ⟨h.1, ih h.2⟩)

private theorem first (j : C → Fin m) (mono : Monotone j) {u v : List C} {y : C}
    (less : ∀ x ∈ u, x < y) (hv : Desc (y :: v)) (k : Nat) (bound : (j y).val < k) :
    groups j u k < groups j (y :: v) k := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ bound).elim
  | succ k ih =>
    rw [groups, groups, List.cons_lt_cons_iff]
    rcases (Nat.le_of_lt_succ bound).eq_or_lt with e | e
    · left
      rw [List.filter_cons, if_pos (decide_eq_true e)]
      generalize he : u.filter _ = s
      cases s with
      | nil => exact List.nil_lt_cons _ _
      | cons x xs =>
        refine List.cons_lt_cons_iff.mpr (.inl (less x ?_))
        exact List.mem_of_mem_filter (by rw [he]; exact List.mem_cons_self : x ∈ u.filter
          (fun c => decide ((j c).val = k)))
    · right
      refine ⟨?_, ih e⟩
      have skip (x : C) (le : x ≤ y) : ¬decide ((j x).val = k) = true :=
        fun eq => (Nat.lt_of_le_of_lt (mono le) e).ne (of_decide_eq_true eq)
      exact (List.filter_eq_nil_iff.mpr (fun x hx => skip x (less x hx).le)).trans
        (List.filter_eq_nil_iff.mpr (fun x hx => skip x (by
          rcases List.mem_cons.mp hx with rfl | h
          · exact le_rfl
          · exact (List.pairwise_cons.mp hv).1 x h))).symm

private theorem strict (j : C → Fin m) (mono : Monotone j) {u v : List C}
    (hu : Desc u) (hv : Desc v) (lt : u < v) : groups j u m < groups j v m := by
  change List.Lex (fun x y => x < y) u v at lt
  induction lt with
  | nil => exact first j mono (by simp) hv _ (Fin.isLt _)
  | rel h =>
    refine first j mono ?_ hv _ (Fin.isLt _)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact lt_of_le_of_lt ((List.pairwise_cons.mp hu).1 x hx) h
  | cons _ ih =>
    exact prepend j m (ih (List.pairwise_cons.mp hu).2 (List.pairwise_cons.mp hv).2) _

/-- Strict comparison agrees in both directions, including proper prefixes. -/
theorem groups_lt_iff (j : C → Fin m) (mono : Monotone j) {u v : List C}
    (hu : Desc u) (hv : Desc v) : groups j u m < groups j v m ↔ u < v := by
  refine ⟨fun h => ?_, strict j mono hu hv⟩
  rcases lt_trichotomy u v with lt | rfl | gt
  · exact lt
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (strict j mono hv hu gt).le).elim

/-- A query may be any nonincreasing word. Donors may have arbitrary order. -/
theorem cursor_iff (j : C → Fin m) (mono : Monotone j) (src q : List C) (i : Nat)
    (hq : Desc q) (hi : i < src.length) :
    i < cursor src q ↔ groups j (ν (src.take (i+1))) m ≤ groups j q m := by
  rw [skip_donor_iff src q i hq hi, ← not_lt, ← not_lt,
    groups_lt_iff j mono hq (desc_ν _)]

#print axioms group_shape
#print axioms groups_lt_iff
#print axioms cursor_iff
end R4ReverseColors
