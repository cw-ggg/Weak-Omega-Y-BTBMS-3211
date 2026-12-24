import BTBMS.Plan.U2
import R4ForestFiber

/-! Equality steps between the left and right cuts at a single paid word. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan

section Cut
variable {A : Type} [LinearOrder A]

private theorem single_le {x y : A} (xy : x ≤ y) (tail : List A) : [x] ≤ y :: tail := by
  rcases xy.eq_or_lt with rfl | lt
  · exact (cons_le_cons_iff' _ _ _).2 (nil_le_list _)
  exact (List.cons_lt_cons_iff.2 (Or.inl lt)).le

/-- Non-strict endpoint version of the normalized append bound. -/
theorem no_overshoot {x : A} {v w : List A} (ord : Noninc v) (lt : v < w)
    (low : ∀ y ∈ w, x ≤ y) : nuStep v x ≤ w := by
  rw [nuStep_eq_takeWhile ord]
  clear ord
  induction w generalizing v with
  | nil => exact (List.not_lt_nil _ lt).elim
  | cons y ys ih =>
    have xy := low y List.mem_cons_self
    cases v with
    | nil => exact single_le xy _
    | cons z zs =>
      rw [List.takeWhile_cons]
      split
      · rw [List.cons_append]
        rcases List.cons_lt_cons_iff.1 lt with zy | ⟨rfl, tailLt⟩
        · exact (List.cons_lt_cons_iff.2 (.inl zy)).le
        exact (cons_le_cons_iff' _ _ _).2 (ih tailLt fun u hu => low _ (List.mem_cons_of_mem _ hu))
      · exact single_le xy _

/-- `ks` stops immediately before the first unpaid key. An exhausted `ks` can
therefore stand for either the physical end of the row or an unpaid barrier. -/
structure Left (ks w : List A) (k : Nat) : Prop where
  ok : k ≤ ks.length
  below : cutQuery ks k < w
  maximal : k < ks.length → w ≤ cutQuery ks (k + 1)

variable {ks w : List A} {k : Nat} {c : A}

theorem Left.atEnd (h : Left ks w k) (red : Noninc w) (done : k = ks.length) :
    cursor ks w = k := cursor_unique red h.ok h.below.le (fun lt => (lt.ne done).elim)

/-- A paid residual letter either survives and exceeds `c`, or is exactly `c`
and is the only additional letter consumed by the right cursor. -/
theorem Left.next (h : Left ks w k) (red : Noninc w) (last : w.getLast? = some c)
    (hk : k < ks.length) :
    (cursor ks w = k ∧ c < ks[k]) ∨
    (cursor ks w = k + 1 ∧ ks[k] = c ∧ cutQuery ks (k+1) = w) := by
  rcases (h.maximal hk).eq_or_lt with eq | over
  · right
    have ec : ks[k] = c := by
      rw [eq, cutQuery_succ hk, nuStep, List.getLast?_concat] at last
      exact Option.some.inj last
    exact ⟨cursor_unique red hk eq.ge (by rw [eq]; exact cutQuery_lt_succ _), ec, eq.symm⟩
  left
  refine ⟨cursor_unique red h.ok h.below.le (fun _ => over), ?_⟩
  by_contra! small
  rw [cutQuery_succ hk] at over
  apply (not_le_of_gt over) (no_overshoot (cutQuery_noninc _ _) h.below ?_)
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 last
  intro y hy
  rcases List.mem_append.1 hy with mem | mem
  · exact small.trans ((List.pairwise_append.1 red).2.2 y mem c List.mem_cons_self)
  · rwa [List.mem_singleton.1 mem]

end Cut

/-- Root slots with one fixed old parent. A slot here comprises its full height.
Following columns are compared separately after the residual root row. -/
inductive Edit {A : Type} [LinearOrder A] (pivot : A) : List A → List A → Prop
  | keep {x xs} : pivot < x → Edit pivot (x :: xs) (x :: xs)
  | eat {xs} : (∀ y, xs.head? = some y → y ≤ pivot) → Edit pivot (pivot :: xs) xs

variable {A S B : Type} [LinearOrder A] [LinearOrder S] [LinearOrder B]

/-- The height comparison is needed only against the last paid colour, and
only at the common old parent. The next slot can have a different parent. -/
theorem Left.edit {ks w : List A} {c : A} {k : Nat} (h : Left ks w k) (red : Noninc w)
    (last : w.getLast? = some c) (hk : k < ks.length) {x p : S} {xs : List S}
    (equal : ks[k] = c → x = p) (higher : c < ks[k] → p < x)
    (row : ∀ y, xs.head? = some y → y ≤ x) :
    Edit p (x :: xs) ((x :: xs).drop (cursor ks w - k)) := by
  rcases h.next red last hk with ⟨eq, high⟩ | ⟨eq, same, _⟩
  · rw [eq, Nat.sub_self, List.drop_zero]
    exact .keep (higher high)
  · rw [eq, Nat.add_sub_cancel_left, ← equal same]
    exact .eat row

namespace Edit
variable {p : S} {u u' v v' : List S}

theorem strict (hu : Edit p u u') (hv : Edit p v v') (lt : u < v) : u' < v' := by
  cases hu with
  | keep h =>
    cases hv with
    | keep => exact lt
    | eat =>
      rcases List.cons_lt_cons_iff.1 lt with bad | ⟨eq, _⟩
      · exact (lt_asymm h bad).elim
      · exact (h.ne eq.symm).elim
  | eat row =>
    cases hv with
    | keep high =>
      cases u' with
      | nil => exact List.nil_lt_cons _ _
      | cons y ys => exact List.cons_lt_cons_iff.2 (.inl (lt_of_le_of_lt (row y rfl) high))
    | eat => exact ((List.cons_lt_cons_iff.1 lt).resolve_left (lt_irrefl _)).2

theorem unique (hu : Edit p u u') (hv : Edit p u v') : u' = v' := by
  cases hu <;> cases hv <;> first | rfl | exact (lt_irrefl _ (by assumption)).elim

/-- The body is retained in full, also when the new root row is empty. -/
theorem block (hu : Edit p u u') (hv : Edit p v v') {b d : B}
    (old : toLex (u, b) < toLex (v, d)) : toLex (u', b) < toLex (v', d) := by
  rw [Prod.Lex.lt_iff] at old ⊢
  rcases old with lt | ⟨eq, lt⟩
  · exact .inl (hu.strict hv lt)
  · change u = v at eq
    subst v
    exact .inr ⟨hu.unique hv, lt⟩

end Edit

#print axioms no_overshoot
#print axioms Left.next
#print axioms Left.edit
#print axioms Edit.block

section Rows
variable {I R L M : Type} [LinearOrder I] [OrderBot I] [LinearOrder L] [OrderBot L]

def firstName (label : S → L) (xs : List S) : L := (xs.head?.map label).getD ⊥

variable {label : S → L}

theorem firstName_mono (mono : Monotone label) : Monotone (firstName label) := by
  intro u v le
  cases u with
  | nil => exact bot_le
  | cons x xs =>
    cases v with
    | nil => exact (not_le_of_gt (List.nil_lt_cons x xs) le).elim
    | cons y ys =>
      apply mono (show x ≤ y from ?_)
      rcases le.eq_or_lt with eq | lt
      · exact (List.cons.inj eq).1.le
      rcases List.cons_lt_cons_iff.1 lt with lt | ⟨eq, _⟩
      · exact lt.le
      · exact eq.le

theorem Edit.name {p : S} {u v : List S} (h : Edit p u v) (mono : Monotone label) :
    firstName label v ≤ firstName label u := by
  cases h with
  | keep => exact le_rfl
  | eat row =>
    cases v with
    | nil => exact bot_le
    | cons y ys => exact mono (row y rfl)

/-- Link the slot comparison to the whole-sequence transfer. The old fibre has
one fixed parent, hence one slot `p` for its threshold colour. -/
theorem movedOfEdits {U T : Table R L (List S ×ₗ B) M} {D : Tails I R} {d : I → R}
    {a : L} {p : S} (old : U.candidate D a d) (inside : ∀ i, T.member (d i))
    (u v : I → List S) (body : I → B) (pre : ∀ i, U.key (d i) = toLex (u i, body i))
    (post : ∀ i, T.key (d i) = toLex (v i, body i)) (edits : ∀ i, Edit p (u i) (v i))
    (mono : Monotone label) (before : ∀ i, firstName label (u i) = a)
    (after : ∀ i, T.name (d i) = firstName label (v i))
    (minimum : ∃ i, ∀ j, T.name (d i) ≤ T.name (d j)) : T.Moved D a d := by
  have desc : StrictAnti (T.key ∘ d) := by
    intro i j lt
    have cmp := old.2.2 lt
    simp only [Function.comp_apply, pre] at cmp
    simp only [Function.comp_apply, post]
    exact (edits j).block (edits i) cmp
  refine ⟨old.1, inside, desc, ?_, ?_, minimum⟩
  · intro i
    rw [after, ← before i]
    exact (edits i).name mono
  · intro i j le
    rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    have cmp := desc lt
    simp only [Function.comp_apply, post, Prod.Lex.lt_iff, ofLex_toLex] at cmp
    simp only [Function.comp_apply, after]
    exact firstName_mono mono (cmp.elim (fun h => h.le) fun h => h.1.le)

#print axioms movedOfEdits
end Rows
end R4Forest
