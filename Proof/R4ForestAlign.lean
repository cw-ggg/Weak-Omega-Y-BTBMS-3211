import R4ForestSender

/-! Compare two readings of a single frozen history and stop at the first unpaid key. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan BTBMS.Closure

variable {A B C : Type} [LinearOrder A] [LinearOrder B]

/-- No extension of either numbering outside the common support is needed. -/
theorem cursor_change {f : C → A} {g : C → B}
    (s q : List C) (comp : ∀ x ∈ s, ∀ y ∈ q,
      (f x < f y ↔ g x < g y) ∧ (f y < f x ↔ g y < g x)) :
    cursor (s.map f) (nu (q.map f)) = cursor (s.map g) (nu (q.map g)) := by
  rw [cursor_nu, cursor_nu]
  induction s generalizing q with
  | nil => simp [cursor]
  | cons x xs ih =>
    induction q with
    | nil => simp [cursor]
    | cons y ys iq =>
      have h := comp x List.mem_cons_self y List.mem_cons_self
      have tail := ih (y :: ys) fun z hz => comp z (List.mem_cons_of_mem _ hz)
      have qry := iq fun z hz u hu => comp z hz u (List.mem_cons_of_mem _ hu)
      have both := ih ys fun z hz u hu => comp z (List.mem_cons_of_mem _ hz) u
        (List.mem_cons_of_mem _ hu)
      have eq : f x = f y ↔ g x = g y := by
        rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
          h.1, h.2]
      simp only [List.map_cons] at qry tail ⊢
      conv_rhs => rw [cursor]
      rw [cursor]
      simp only [h.1, eq]
      split
      · exact congrArg Nat.succ tail
      · split
        · exact congrArg Nat.succ both
        · exact qry

/-- Only the first unpaid letter matters. All later keys can be arbitrary. -/
theorem cursor_stop {s q rest : List A} {x : A} (high : ∀ y ∈ q, y < x) :
    cursor (s ++ x :: rest) q = cursor s q := by
  induction s, q using cursor.induct with
  | case1 q =>
    have lt : cursor [x] q < [x].length := by rw [cursor_singleton_of_lt x q high]; exact Nat.zero_lt_one
    rw [List.nil_append, ← List.singleton_append, cursor_append_of_lt _ lt,
      cursor_singleton_of_lt _ _ high, cursor]
  | case2 => simp [cursor]
  | case3 u us y ys h ih =>
    simp only [List.cons_append, cursor, if_pos h, ih high]
  | case4 us y ys h ih =>
    have tail := ih fun v hv => high v (List.mem_cons_of_mem _ hv)
    simp only [List.cons_append, cursor, if_neg h, if_true, tail]
  | case5 u us y ys h ne ih =>
    have tail := ih fun v hv => high v (List.mem_cons_of_mem _ hv)
    simp only [List.cons_append] at tail
    simp only [List.cons_append, cursor, if_neg h, if_neg ne, tail]

/-- Left labels are old positions on this history. Right labels are offsets
relative to the owner of this particular key, fixed under both readings. -/
def tag (p : C → Nat) : C ⊕ Nat → Bool × Nat
  | .inl i => (false, p i)
  | .inr j => (true, j)

def readKey (p : C → Nat) (t : Tree (C ⊕ Nat)) : WithTop Key := ↑(t.map (tag p))

theorem readKey_lt [LinearOrder C] {p r : C → Nat} (hp : StrictMono p) (hr : StrictMono r)
    (s t : Tree (C ⊕ Nat)) : readKey p s < readKey p t ↔ readKey r s < readKey r t := by
  have same : ∀ x y, keyLabelCmp (tag p x) (tag p y) = keyLabelCmp (tag r x) (tag r y) := by
    intro x y
    cases x <;> cases y <;> try rfl
    rename_i i j
    change compare (p i) (p j) = compare (r i) (r j)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [compare_lt_iff_lt.2 (hp h), compare_lt_iff_lt.2 (hr h)]
    · simp
    · rw [compare_gt_iff_gt.2 (hp h), compare_gt_iff_gt.2 (hr h)]
  rw [readKey, readKey, readKey, readKey, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
    Key.lt_iff_keyCmp, Key.lt_iff_keyCmp, keyCmp, keyCmp, cmp_map2_D7 same]

namespace Exit
variable {F : Exit} {x : Nat} {o : ColAddr} {p : C → Nat}

/-- The physical query from the dropped record has the same cursor on each
sender as a right cut on paid colours. `suffix` may be empty. -/
theorem aligned {col : Tree (C ⊕ Nat) → B} (resolved : F.c.resolve 0 x = some o)
    (s q : List (Tree (C ⊕ Nat))) (suffix : List (WithTop Key))
    (src : actualKeys F.E o = s.map (readKey p) ++ suffix)
    (qry : (actualKeys F.E F.c).take (F.k + 1) = q.map (readKey p))
    (barrier : ∀ z, suffix.head? = some z → ∀ y ∈ q.map (readKey p), y < z)
    (paid : ∀ u ∈ s, ∀ v ∈ q, (readKey p u < readKey p v ↔ col u < col v) ∧
      (readKey p v < readKey p u ↔ col v < col u)) :
    F.reply x = (parents F.E o)[cursor (s.map col) (nu (q.map col))]? := by
  unfold reply respEdge
  rw [resolved, Option.bind_some, Scan.resp_eq_parents, src, query, cutQuery, qry,
    ← cursor_change s q paid]
  cases suffix with
  | nil => rw [List.append_nil]
  | cons z rest =>
    rw [cursor_nu, cursor_nu, cursor_stop (barrier z rfl)]

end Exit
#print axioms cursor_change
#print axioms cursor_stop
#print axioms readKey_lt
#print axioms Exit.aligned
end R4Forest
