import Mathlib.Data.List.Lex

/-! Finite words over a linearly ordered alphabet, with lexicographic order. -/
namespace WordPrice

variable {A : Type*} [LinearOrder A]

abbrev Desc (s : List A) : Prop := s.Pairwise (fun x y => y ≤ x)

def push (s : List A) (a : A) : List A :=
  s.takeWhile (fun x => decide (a ≤ x)) ++ [a]

def ν (w : List A) : List A := w.foldl push []

variable {x y a b : A} {s q : List A}

@[simp] theorem push_nil (a : A) : push [] a = [a] := rfl

theorem push_keep (h : a ≤ x) (s : List A) : push (x :: s) a = x :: push s a := by
  simp [push, h]

theorem push_erase (h : x < a) (s : List A) : push (x :: s) a = [a] := by
  simp [push, not_le.mpr h]

theorem desc_push (hs : Desc s) (a : A) : Desc (push s a) := by
  induction s with
  | nil => exact List.pairwise_singleton _ _
  | cons x s ih =>
    rcases lt_or_ge x a with h | h
    · rw [push_erase h]
      exact List.pairwise_singleton _ _
    rw [push_keep h]
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hx z ((List.takeWhile_sublist _).subset hz)
    · exact (List.mem_singleton.mp hz).symm ▸ h

theorem desc_ν (w : List A) : Desc (ν w) := by
  suffices ∀ s : List A, Desc s → Desc (w.foldl push s) from this [] List.Pairwise.nil
  induction w with
  | nil => exact fun _ hs => hs
  | cons x xs ih => exact fun _ hs => ih _ (desc_push hs x)

/-- (1) Even an arbitrary accumulator strictly increases. -/
theorem lt_push (s : List A) (a : A) : s < push s a := by
  induction s with
  | nil => exact List.nil_lt_cons _ _
  | cons x s ih =>
    rcases le_or_gt a x with h | h
    · rw [push_keep h, List.cons_lt_cons_self]
      exact ih
    · rw [push_erase h]
      exact List.cons_lt_cons_iff.mpr (.inl h)

private theorem head_lt_singleton (h : x :: s < [a]) : x < a := by
  exact (List.cons_lt_cons_iff.mp h).resolve_right fun h' => List.not_lt_nil _ h'.2

private theorem push_of_lt_singleton (h : q < [a]) : push q a = [a] := by
  cases q with
  | nil => rfl
  | cons x q => exact push_erase (head_lt_singleton h) q

private theorem consLE : x :: s ≤ y :: q ↔ x < y ∨ x = y ∧ s ≤ q := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq,
    and_or_left, or_assoc]

/-- (2) The upper endpoint is constant throughout the half-open interval. -/
theorem push_interval (lo : s ≤ q) (hi : q < push s a) : push q a = push s a := by
  induction s generalizing q with
  | nil => exact push_of_lt_singleton hi
  | cons x s ih =>
    rcases lt_or_ge x a with hx | hx
    · rw [push_erase hx] at hi ⊢
      exact push_of_lt_singleton hi
    rw [push_keep hx] at hi ⊢
    cases q with
    | nil => exact absurd lo (not_le.mpr (List.nil_lt_cons _ _))
    | cons y q =>
      have hxy : x = y := by
        apply le_antisymm
        · exact (consLE.mp lo).elim le_of_lt fun h => h.1.le
        · exact (List.cons_lt_cons_iff.mp hi).elim le_of_lt fun h => h.1.le
      subst y
      rw [push_keep hx, List.cons.injEq]
      exact ⟨rfl, ih (((consLE.mp lo).resolve_left (lt_irrefl _)).2)
        (List.cons_lt_cons_self.mp hi)⟩

private theorem push_mono_letter (s : List A) (h : a ≤ b) : push s a ≤ push s b := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  induction s with
  | nil => exact consLE.mpr (.inl h)
  | cons x s ih =>
    rcases le_or_gt b x with hx | hx
    · rw [push_keep hx, push_keep (h.le.trans hx)]
      exact List.cons_le_cons _ ih
    rw [push_erase hx]
    rcases le_or_gt a x with ha | ha
    · rw [push_keep ha]
      exact consLE.mpr (.inl hx)
    · rw [push_erase ha]
      exact consLE.mpr (.inl h)

private theorem le_fold (s w : List A) : s ≤ w.foldl push s := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons x w ih => exact (lt_push s x).le.trans (ih _)

private theorem fold_cons (s : List A) {w : List A} (h : ∀ z ∈ w, z ≤ x) :
    w.foldl push (x :: s) = x :: w.foldl push s := by
  induction w generalizing s with
  | nil => rfl
  | cons y w ih =>
    rw [List.foldl_cons, List.foldl_cons, push_keep (h y List.mem_cons_self)]
    exact ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem ν_of_desc (h : Desc q) : ν q = q := by
  induction q with
  | nil => rfl
  | cons y q ih =>
    obtain ⟨hy, hq⟩ := List.pairwise_cons.mp h
    change q.foldl push [y] = y :: q
    rw [fold_cons [] hy]
    exact congrArg (y :: ·) (ih hq)

/-- Replay only the suffix after the maximal common prefix. -/
private theorem replay (hq : Desc q) (lo : s < q) :
    ∃ v : List A, v ≠ [] ∧ Desc v ∧ List.IsSuffix v q ∧ v.foldl push s = q := by
  induction s generalizing q with
  | nil =>
    refine ⟨q, ?_, hq, List.suffix_refl _, ν_of_desc hq⟩
    intro he
    exact List.not_lt_nil _ (he ▸ lo)
  | cons x s ih =>
    cases q with
    | nil => exact absurd lo (List.not_lt_nil _)
    | cons y q =>
      rcases List.cons_lt_cons_iff.mp lo with hxy | ⟨rfl, hlt⟩
      · refine ⟨y :: q, List.cons_ne_nil _ _, hq, List.suffix_refl _, ?_⟩
        rw [List.foldl_cons, push_erase hxy]
        exact ν_of_desc hq
      · obtain ⟨hx, hq'⟩ := List.pairwise_cons.mp hq
        obtain ⟨v, hv, hd, hs, he⟩ := ih hq' hlt
        refine ⟨v, hv, hd, hs.trans (List.suffix_cons _ _), ?_⟩
        rw [fold_cons s (fun z hz => hx z (hs.subset hz)), he]

/-- (3) Every interior price is reachable by a nonempty descending word below `a`. -/
theorem exists_tail (hq : Desc q) (lo : s < q) (hi : q < push s a) :
    ∃ v : List A, v ≠ [] ∧ Desc v ∧ List.IsSuffix v q ∧
      (∀ z ∈ v, z < a) ∧ v.foldl push s = q := by
  obtain ⟨v, hv, hd, hs, he⟩ := replay hq lo
  refine ⟨v, hv, hd, hs, ?_, he⟩
  cases v with
  | nil => exact (hv rfl).elim
  | cons x w =>
    have hx : x < a := by
      apply lt_of_not_ge
      intro hax
      exact hi.not_ge ((push_mono_letter s hax).trans ((le_fold (push s x) w).trans_eq he))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact lt_of_le_of_lt ((List.pairwise_cons.mp hd).1 z hz) hx

/-- (4) When `b` is least, appending it cannot reach a word ending strictly above it. -/
theorem between_min {β : List A} (hb : ∀ z, b ≤ z) (hβ : Desc β)
    (hne : β ≠ []) (hlast : b < β.getLast hne) (lo : s < β) :
    s < push s b ∧ push s b < β := by
  refine ⟨lt_push s b, ?_⟩
  rcases lt_trichotomy (push s b) β with h | h | h
  · exact h
  · subst β
    simp [push] at hlast
  · obtain ⟨v, hv, _, _, hsmall, _⟩ := exists_tail hβ lo h
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hv
    exact absurd (hsmall x List.mem_cons_self) (not_lt.mpr (hb x))

/-! ## The raw scan
The definition below is copied verbatim from BTBMS/Plan/Spine.lean (D2.1).
The proof works directly with `push`, without assuming any scan specification. -/

/-- §1.2 / D2.1: the raw two-cursor scan (generic form of the locked `scanCount`): advance the
source cursor when `x ≤ y`, the query cursor when `x ≥ y`; returns the final source cursor. -/
def cursor {α : Type} [LinearOrder α] : List α → List α → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    if x < y then cursor xs (y :: ys) + 1
    else if x = y then cursor xs ys + 1
    else cursor (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Prepend a source letter unless the reduced suffix already starts above it. -/
private def front (x : A) : List A → List A
  | [] => [x]
  | z :: zs => if x < z then z :: zs else x :: z :: zs

private theorem front_push (x a : A) (s : List A) :
    front x (push s a) = push (front x s) a := by
  cases s with
  | nil =>
    rcases lt_or_ge x a with h | h
    · simp [front, push_erase h, h]
    · simp [front, push_keep h, not_lt.mpr h]
  | cons z zs =>
    rcases lt_or_ge x z with hx | hx
    · rw [front, if_pos hx]
      rcases le_or_gt a z with ha | ha
      · rw [push_keep ha, front, if_pos hx]
      · rw [push_erase ha, front, if_pos (hx.trans ha)]
    · rw [front, if_neg (not_lt.mpr hx)]
      rcases le_or_gt a z with ha | ha
      · rw [push_keep (ha.trans hx), push_keep ha, front, if_neg (not_lt.mpr hx)]
      rcases le_or_gt a x with h | h
      · rw [push_keep h, push_erase ha, front, if_neg (not_lt.mpr h)]
      · rw [push_erase h, push_erase ha, front, if_pos h]

private theorem front_fold (x : A) (s w : List A) :
    front x (w.foldl push s) = w.foldl push (front x s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [List.foldl_cons, List.foldl_cons, ih, front_push]

private theorem ν_cons (x : A) (xs : List A) : ν (x :: xs) = front x (ν xs) :=
  (front_fold x [] xs).symm

private theorem desc_tail_lt (hd : Desc (y :: q)) (h : y < x) (xs : List A) :
    q < x :: xs := by
  cases q with
  | nil => exact List.nil_lt_cons _ _
  | cons z zs =>
    exact List.cons_lt_cons_iff.mpr (.inl (lt_of_le_of_lt
      ((List.pairwise_cons.mp hd).1 z List.mem_cons_self) h))

private theorem nilLE (t : List A) : [] ≤ t := by
  cases t with
  | nil => exact le_rfl
  | cons z zs => exact (List.nil_lt_cons _ _).le

private theorem front_lt_case (h : x < y) (t : List A) :
    front x t ≤ y :: q ↔ t ≤ y :: q := by
  cases t with
  | nil => exact iff_of_true (consLE.mpr (.inl h)) (nilLE _)
  | cons z zs =>
    rw [front]
    split
    · exact Iff.rfl
    · rename_i hz
      exact iff_of_true (consLE.mpr (.inl h)) (consLE.mpr (.inl (lt_of_le_of_lt (not_lt.mp hz) h)))

private theorem front_eq_case (hd : Desc (y :: q)) (t : List A) :
    front y t ≤ y :: q ↔ t ≤ q := by
  cases t with
  | nil => exact iff_of_true (List.cons_le_cons y (nilLE _)) (nilLE _)
  | cons z zs =>
    rw [front]
    split
    · rename_i hz
      exact iff_of_false (not_le.mpr (List.cons_lt_cons_iff.mpr (.inl hz)))
        (not_le.mpr (desc_tail_lt hd hz _))
    · simp [consLE]

private theorem single_le_front (x : A) (t : List A) : [x] ≤ front x t := by
  cases t with
  | nil => exact le_rfl
  | cons z zs =>
    rw [front]
    split
    · rename_i h
      exact consLE.mpr (.inl h)
    · exact List.cons_le_cons x (nilLE _)

/-- The first `k` source entries have been consumed iff their price fits the query. -/
theorem prefix_le_cursor_iff {α : Type} [LinearOrder α] (src q : List α) (k : Nat)
    (hd : Desc q) (hk : k ≤ src.length) : k ≤ cursor src q ↔ ν (src.take k) ≤ q := by
  induction src, q using cursor.induct generalizing k with
  | case1 q =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact iff_of_true (Nat.zero_le _) (nilLE _)
  | case2 x xs =>
    cases k with
    | zero => exact iff_of_true (Nat.zero_le _) (nilLE _)
    | succ k =>
      rw [cursor, List.take_succ_cons, ν_cons]
      exact iff_of_false (Nat.not_succ_le_zero _)
        (not_le.mpr ((List.nil_lt_cons x []).trans_le (single_le_front x _)))
  | case3 x xs y ys h ih =>
    cases k with
    | zero => exact iff_of_true (Nat.zero_le _) (nilLE _)
    | succ k =>
      rw [cursor, if_pos h, Nat.succ_le_succ_iff, List.take_succ_cons, ν_cons, front_lt_case h]
      exact ih k hd (Nat.le_of_succ_le_succ hk)
  | case4 xs y ys h ih =>
    cases k with
    | zero => exact iff_of_true (Nat.zero_le _) (nilLE _)
    | succ k =>
      rw [cursor, if_neg h, if_pos rfl, Nat.succ_le_succ_iff, List.take_succ_cons, ν_cons,
        front_eq_case hd]
      exact ih k (List.pairwise_cons.mp hd).2 (Nat.le_of_succ_le_succ hk)
  | case5 x xs y ys h1 h2 ih =>
    have hyx : y < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    rw [cursor, if_neg h1, if_neg h2, ih k (List.pairwise_cons.mp hd).2 hk]
    cases k with
    | zero => exact iff_of_true (nilLE _) (nilLE _)
    | succ k =>
      rw [List.take_succ_cons, ν_cons]
      exact iff_of_false (not_le.mpr ((desc_tail_lt hd hyx []).trans_le (single_le_front x _)))
        (not_le.mpr ((List.cons_lt_cons_iff.mpr (.inl hyx)).trans_le (single_le_front x _)))

/-- A donor at zero-based position `i` is skipped exactly when the inclusive prefix fits. -/
theorem skip_donor_iff {α : Type} [LinearOrder α] (src q : List α) (i : Nat)
    (hd : Desc q) (hi : i < src.length) :
    i < cursor src q ↔ ν (src.take (i + 1)) ≤ q :=
  prefix_le_cursor_iff src q (i + 1) hd hi

end WordPrice

#print axioms WordPrice.desc_push
#print axioms WordPrice.desc_ν
#print axioms WordPrice.ν_of_desc
#print axioms WordPrice.lt_push
#print axioms WordPrice.push_interval
#print axioms WordPrice.exists_tail
#print axioms WordPrice.between_min
#print axioms WordPrice.prefix_le_cursor_iff
#print axioms WordPrice.skip_donor_iff
