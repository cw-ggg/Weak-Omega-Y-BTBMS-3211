import WordPrice

/-! Raw queries and boundaries of the unconsumed donor suffix. -/
namespace WordPrice

variable {A : Type} [LinearOrder A]

/-! Only the final source cursor is invariant. The query cursor and the trace may change. -/

private theorem cursor_cons_congr {q r : List A} (h : ∀ src, cursor src q = cursor src r)
    (x : A) (src : List A) : cursor src (x :: q) = cursor src (x :: r) := by
  induction src with
  | nil => simp [cursor]
  | cons z zs ih =>
    conv_lhs => rw [cursor]
    conv_rhs => rw [cursor]
    split
    · rw [ih]
    · split <;> rw [h]

private theorem cursor_small {x a : A} (h : x < a) (r src : List A) :
    cursor src (x :: a :: r) = cursor src (a :: r) := by
  induction src with
  | nil => simp [cursor]
  | cons z zs ih =>
    rw [cursor]
    rcases lt_trichotomy z x with hz | rfl | hz
    · conv_rhs => rw [cursor, if_pos (hz.trans h)]
      rw [if_pos hz, ih]
    · simp only [lt_irrefl, if_false, if_true]
      conv_rhs => rw [cursor, if_pos h]
    · rw [if_neg (not_lt.mpr hz.le), if_neg hz.ne']

/-- One step of reduction can be performed before the scan, even if more query
letters remain. Only a strictly smaller suffix may be removed. -/
private theorem cursor_push {s : List A} (hs : Desc s) (a : A) (r src : List A) :
    cursor src (push s a ++ r) = cursor src (s ++ a :: r) := by
  induction s generalizing src with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    rw [List.cons_append]
    rcases le_or_gt a x with h | h
    · rw [push_keep h, List.cons_append]
      exact cursor_cons_congr (ih ht) _ _
    · have he : push s a = [a] := by
        cases s with
        | nil => rfl
        | cons z zs => exact push_erase (lt_of_le_of_lt (hx z List.mem_cons_self) h) _
      rw [push_erase h, ← cursor_cons_congr (ih ht) x src, he, List.singleton_append]
      exact (cursor_small h r src).symm

private theorem cursor_fold (w s r src : List A) (hs : Desc s) :
    cursor src (w.foldl push s ++ r) = cursor src (s ++ (w ++ r)) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldl_cons, ih _ (desc_push hs x), cursor_push hs, List.cons_append]

/-- Normalizing an arbitrary raw query leaves the final source position unchanged. -/
theorem cursor_nu (src q : List A) : cursor src (ν q) = cursor src q := by
  simpa only [ν, List.append_nil, List.nil_append] using cursor_fold q [] [] src List.Pairwise.nil

theorem raw_prefix_le_cursor_iff (src q : List A) (k : Nat) (hk : k ≤ src.length) :
    k ≤ cursor src q ↔ ν (src.take k) ≤ ν q := by
  rw [← cursor_nu src q, prefix_le_cursor_iff src (ν q) k (desc_ν q) hk]

/-- The inclusive prefix ending at donor index `i` determines whether it is skipped. -/
theorem raw_skip_donor_iff (src q : List A) (i : Nat) (hi : i < src.length) :
    i < cursor src q ↔ ν (src.take (i + 1)) ≤ ν q :=
  raw_prefix_le_cursor_iff src q (i + 1) hi

theorem cursor_le_length (src q : List A) : cursor src q ≤ src.length := by
  induction src, q using cursor.induct with
  | case1 q => simp [cursor]
  | case2 x xs => simp [cursor]
  | case3 x xs y ys h ih => rw [cursor, if_pos h]; exact Nat.succ_le_succ ih
  | case4 xs y ys h ih => rw [cursor, if_neg h, if_pos rfl]; exact Nat.succ_le_succ ih
  | case5 x xs y ys h1 h2 ih => rw [cursor, if_neg h1, if_neg h2]; exact ih

/-! The join is the raw query followed by the unconsumed source suffix. -/

def join (src q : List A) : List A := q ++ src.drop (cursor src q)

private theorem ν_snoc (w : List A) (x : A) : ν (w ++ [x]) = push (ν w) x := by
  rw [ν, List.foldl_append]
  rfl

private theorem ν_append_congr {u v : List A} (h : ν u = ν v) (w : List A) :
    ν (u ++ w) = ν (v ++ w) := by
  simp only [ν, List.foldl_append] at h ⊢
  rw [h]

/-- The price of the first unconsumed donor is recovered immediately after the query. -/
theorem first_unconsumed (src q : List A) (h : cursor src q < src.length) :
    ν (q ++ [src[cursor src q]]) = ν (src.take (cursor src q + 1)) := by
  have lo := (raw_prefix_le_cursor_iff src q _ (cursor_le_length src q)).mp le_rfl
  have hi := lt_of_not_ge (mt (raw_skip_donor_iff src q _ h).mpr (Nat.lt_irrefl _))
  rw [List.take_succ_eq_append_getElem h, ν_snoc] at hi
  rw [List.take_succ_eq_append_getElem h, ν_snoc, ν_snoc, push_interval lo hi]

/-- Every nonempty prefix of the remaining suffix restores the donor boundary.
The take operation may saturate at the end of the source. -/
theorem tail_price (src q : List A) (h : cursor src q < src.length) (n : Nat) :
    ν (q ++ (src.drop (cursor src q)).take (n + 1)) =
      ν (src.take (cursor src q + (n + 1))) := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons,
    show cursor src q + (n + 1) = cursor src q + 1 + n by omega,
    List.take_add (i := cursor src q + 1) (j := n)]
  simpa only [List.append_assoc, List.singleton_append] using
    ν_append_congr (first_unconsumed src q h) ((src.drop (cursor src q + 1)).take n)

private theorem join_take (src q : List A) (n : Nat) :
    (join src q).take (q.length + n) = q ++ (src.drop (cursor src q)).take n := by
  rw [join, List.take_add, List.take_left, List.drop_left]

/-- The suffix retains the actual donor letters at their shifted positions. -/
theorem join_getElem? (src q : List A) (i : Nat) (hc : cursor src q ≤ i) :
    (join src q)[q.length + (i - cursor src q)]? = src[i]? := by
  rw [join, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_drop, Nat.add_sub_of_le hc]

/-- Source position `i` is now at position `q.length + (i - cursor src q)`.
The inclusive boundary at that position is exactly the original price. -/
theorem join_boundary (src q : List A) (i : Nat) (hc : cursor src q ≤ i) (hi : i < src.length) :
    ν ((join src q).take (q.length + (i - cursor src q) + 1)) = ν (src.take (i + 1)) := by
  rw [Nat.add_assoc, join_take, tail_price src q (hc.trans_lt hi), ← Nat.add_assoc,
    Nat.add_sub_of_le hc]

private theorem le_fold (s w : List A) : s ≤ w.foldl push s := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons x w ih => exact (lt_push s x).le.trans (ih _)

/-- A single formula includes the empty prefix, exhausted sources and oversized takes. -/
theorem join_prefix_price (src q : List A) (n : Nat) :
    ν ((join src q).take (q.length + n)) =
      max (ν q) (ν (src.take (cursor src q + n))) := by
  rw [join_take]
  have lo := (raw_prefix_le_cursor_iff src q _ (cursor_le_length src q)).mp le_rfl
  cases n with
  | zero => simp only [Nat.add_zero, List.take_zero, List.append_nil, max_eq_left lo]
  | succ n =>
    rcases lt_or_ge (cursor src q) src.length with h | h
    · have he := tail_price src q h n
      rw [← he, max_eq_right]
      rw [ν, ν, List.foldl_append]
      exact le_fold _ _
    · rw [List.take_of_length_le h] at lo
      rw [List.drop_eq_nil_of_le h, List.take_nil, List.append_nil,
        List.take_of_length_le (h.trans (Nat.le_add_right _ _)), max_eq_left lo]

/-- The price of the entire joined word, including the case of an empty remainder. -/
theorem join_price (src q : List A) : ν (join src q) = max (ν q) (ν src) := by
  have h : (join src q).length ≤ q.length + src.length := by
    rw [join, List.length_append, List.length_drop]
    omega
  have he := join_prefix_price src q src.length
  rw [List.take_of_length_le h, List.take_of_length_le (Nat.le_add_left _ _)] at he
  exact he

end WordPrice

#print axioms WordPrice.cursor_nu
#print axioms WordPrice.raw_prefix_le_cursor_iff
#print axioms WordPrice.raw_skip_donor_iff
#print axioms WordPrice.cursor_le_length
#print axioms WordPrice.first_unconsumed
#print axioms WordPrice.tail_price
#print axioms WordPrice.join_getElem?
#print axioms WordPrice.join_boundary
#print axioms WordPrice.join_prefix_price
#print axioms WordPrice.join_price
