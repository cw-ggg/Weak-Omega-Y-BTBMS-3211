import LetterHeight
import WordJoin

/-! From zero-based labeled heads to the literal `retain`, `prepend`, and `fs` operations. -/
set_option autoImplicit false
namespace LetterHeight
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second WordPrice

abbrev Head := Nat × Letter
abbrev Row := List Head

def entry (u : Nat) (h : Head) : Entry := (h.1+1, height u h.2)
def physical (u : Nat) (s : Row) := Column.ofEntries (s.map (entry u))
def letters (s : Row) := s.map Prod.snd
def Good (u : Nat) (s : Row) := ∀ h ∈ s, Legal u h.2

def shift (c d : Nat) (h : Head) : Head := (bump c d h.1, move c d h.2)

theorem raised_entry (c d u : Nat) (h : Head) :
    raised (c+1) d (entry u h) = entry (bump c d u) (shift c d h) := by
  simp only [raised, entry, bump_printed, raise_height, shift]

theorem raise_physical (c d u : Nat) (s : Row) :
    raiseColumn (c+1) d (physical u s) = physical (bump c d u) (s.map (shift c d)) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s h ih =>
    have aux (x : Nat) (q : Row) (p : Head) :
        physical x (q ++ [p]) = (physical x q).snoc (p.1+1) (height x p.2) := by
      rw [physical, List.map_append, Column.ofEntries, List.foldl_append]; rfl
    rw [aux, raiseColumn, ih, List.map_append, List.map_singleton, aux, bump_printed,
      raise_height]; rfl

@[simp] theorem entries_physical (u : Nat) (s : Row) :
    (physical u s).entries = s.map (entry u) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s h ih =>
    unfold physical Column.ofEntries at *
    rw [List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil,
      Column.entries, ih]

/-- The Raw scan returns the actual donor entries beginning at the abstract cursor. -/
theorem retain_cursor {u d : Nat} {s q : Row} (hs : Good u s) (hq : Good (u+d) q) :
    retain (u+1) d (s.map (entry u)) (q.map (entry (u+d))) =
      (s.drop (cursor (letters s) (letters q))).map (entry u) := by
  induction s generalizing q with
  | nil => rw [List.map_nil, retain]; simp
  | cons x xs ih =>
    induction q with
    | nil => rw [List.map_nil, List.map_cons, retain, letters, letters, List.map_cons,
        List.map_nil, cursor, List.drop_zero, List.map_cons]
    | cons y ys jh =>
      have hx := hs x List.mem_cons_self
      have hy := hq y List.mem_cons_self
      have hxs : Good u xs := fun z hz => hs z (List.mem_cons_of_mem _ hz)
      have hys : Good (u+d) ys := fun z hz => hq z (List.mem_cons_of_mem _ hz)
      rw [List.map_cons, List.map_cons, retain]
      change (match TBMS.Native.cmp (raise (u+1) d (height u x.2)) (height (u+d) y.2) with
        | .lt => _ | .eq => _ | .gt => _) = _
      rw [cmp_retain hx hy, letters, letters, List.map_cons, List.map_cons, cursor]
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · rw [compare_lt_iff_lt.mpr h, if_pos h, List.drop_succ_cons]
        exact ih hxs hq
      · rw [compare_eq_iff_eq.mpr h, if_neg (not_lt.mpr h.ge), if_pos h, List.drop_succ_cons]
        exact ih hxs hys
      · rw [compare_gt_iff_gt.mpr h, if_neg (not_lt.mpr h.le), if_neg h.ne']
        exact jh hys

/-- Exact consumed prefix, in terms of the surviving physical entry count. -/
theorem consumed_iff {u d : Nat} {s q : Row} (hs : Good u s) (hq : Good (u+d) q)
    (k : Nat) (hk : k ≤ s.length) :
    k ≤ s.length - (retain (u+1) d (physical u s).entries (physical (u+d) q).entries).length ↔
      ν ((letters s).take k) ≤ ν (letters q) := by
  rw [entries_physical, entries_physical, retain_cursor hs hq, List.length_map, List.length_drop,
    ← raw_prefix_le_cursor_iff _ _ k (by simpa [letters] using hk)]
  omega

/-- The donor parents remain fixed in `prepend`, and only their heights move. -/
theorem high_entries {u : Nat} {s : Row} (hs : Good u s) (d : Nat) :
    (s.map (entry u)).map (fun h => (h.1, raise (u+1) d h.2)) = s.map (entry (u+d)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro h hh
  simp only [Function.comp_apply, entry, align (hs h hh)]

theorem low_entries (c d u : Nat) (s : Row) :
    (s.map (entry u)).map (raised (c+1) d) = (s.map (shift c d)).map (entry (bump c d u)) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun h _ => raised_entry c d u h

/-- One new block. The seam has the shifted shell and unaltered surviving donor heads.
The rest uses Raw column transport, specialized to labeled rows by `raise_physical`. -/
def block (c L : Nat) (q t : Row) (body : List Column) (j : Nat) : List Column :=
  physical (c + (j+1)*L) (q.map (shift c (j*L)) ++ t) ::
    body.map (raiseColumn (c+1) ((j+1)*L))

def focus (c L : Nat) (q : Row) : Focus := ⟨c+1,c+L+1,physical (c+L) q,0,false⟩

theorem prepend_block {c : Nat} {t : Row} (ht : Good c t) (L j : Nat) (q : Row)
    (body : List Column) (last : Column) (fresh : List Column) :
    prepend (focus c L q) ((Expr.ofColumns body).snoc last) (t.map (entry c)) j fresh =
      block c L q t body j ++ fresh := by
  have h : bump c (j*L) (c+L) = c + (j+1)*L := by
    rw [bump, if_neg (by omega), Nat.add_mul, Nat.one_mul]; omega
  simp only [prepend, focus, show c+L+1-(c+1)=L by omega, entries_physical,
    reduceCtorEq, if_false, replace, raised_columns, TBMSY.Band.list_columns,
    high_entries ht, low_entries, h, block, List.cons_append]
  rw [physical, List.map_append]

theorem loop_blocks {c : Nat} {t : Row} (ht : Good c t) (L j n : Nat) (q : Row)
    (body : List Column) (last : Column) :
    loop (focus c L q) ((Expr.ofColumns body).snoc last) (t.map (entry c)) j n =
      (List.range' j n).flatMap (block c L q t body) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [loop, ih, prepend_block ht, List.range'_succ, List.flatMap_cons]

def survivors (s q : Row) : Row := s.drop (cursor (letters s) (letters q))

/-- The whole level-zero ordinary copy, including the cut at the empty initial column. -/
theorem fs_blocks {c L : Nat} {s q : Row} {b : Expr} (past body : List Column)
    (shape : b.columns = past ++ physical c s :: body) (pos : past.length = c)
    (gap : body.length + 1 = L) (hs : Good c s) (hq : Good (c+L) q) (n : Nat) :
    Raw.fs (b.snoc ((physical (c+L) q).snoc (c+1) .nil)) n =
      some (Expr.ofColumns (b.columns ++
        (List.range' 0 n).flatMap (block c L q (survivors s q) body))) := by
  let last := (physical (c+L) q).snoc (c+1) .nil
  let x := b.snoc last
  have len : b.columns.length = c+L := by simp only [shape, List.length_append,
    List.length_cons, pos, gap]
  have idx : x.columns[c]? = some (physical c s) := by
    rw [show x.columns = past ++ physical c s :: (body ++ [last]) by simp [x, Expr.columns, shape],
      List.getElem?_append_right pos.le, pos, Nat.sub_self]; rfl
  have aft : Expr.ofColumns (x.columns.drop (c+1)) = (Expr.ofColumns body).snoc last := by
    rw [show x.columns = (past ++ [physical c s]) ++ (body ++ [last]) by simp [x, Expr.columns, shape],
      show c+1 = (past ++ [physical c s]).length by simp [pos], List.drop_left,
      Expr.ofColumns, List.foldl_append]; rfl
  have ht : Good c (survivors s q) := fun h hh => hs h (List.mem_of_mem_drop hh)
  rw [Raw.fs, run, locate, len, Nat.zero_add]
  change splice 0 x (focus c L q) n = _
  unfold splice
  rw [if_neg (by simp [focus, x, Expr.columns, len]; omega)]
  simp only [show (focus c L q).root = c+1 from rfl, Nat.sub_zero, Nat.add_sub_cancel,
    idx, Option.getD_some, aft, reduceCtorEq, false_and, and_false, if_false]
  rw [show (focus c L q).tail - (c+1) = L by simp [focus],
    show (focus c L q).below = physical (c+L) q from rfl,
    entries_physical, entries_physical, retain_cursor hs hq]
  change some (replace 0 0 (loop (focus c L q) ((Expr.ofColumns body).snoc last)
    ((survivors s q).map (entry c)) 0 n) 0 (b.snoc last)) = _
  rw [loop_blocks ht, replace, fixed0]


/-- The very same donor position survives after translating the query at the cut. -/
theorem cursor_moved (c d : Nat) (s q : List Letter) :
    cursor (s.map (move c d)) (q.map (move c d)) = cursor s q := by
  induction s generalizing q with
  | nil => simp [cursor]
  | cons x xs ih =>
    induction q with
    | nil => simp [cursor]
    | cons y ys jh =>
      rw [List.map_cons, List.map_cons, cursor]
      conv_rhs => rw [cursor]
      simp only [(strict_move c d).lt_iff_lt, (strict_move c d).injective.eq_iff]
      split
      · exact congrArg Nat.succ (ih (y::ys))
      · split
        · exact congrArg Nat.succ (ih ys)
        · exact jh

theorem cursor_shell {c : Nat} {s : Row} (hs : Good c s) (q : Row) (d : Nat) :
    cursor (letters s) (letters (q.map (shift c d))) = cursor (letters s) (letters q) := by
  have eq : (letters s).map (move c d) = letters s := by
    conv_rhs => rw [← List.map_id (letters s)]
    apply List.map_congr_left
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact move_fixed (hs x hx) d
  have h := cursor_moved c d (letters s) (letters q)
  rw [eq] at h
  simpa only [letters, List.map_map, Function.comp_def, shift] using h

/-- For every copy, each retained donor head has its original inclusive boundary. -/
theorem seam_boundary {c : Nat} {s : Row} (hs : Good c s) (q : Row) (d i : Nat)
    (hc : cursor (letters s) (letters q) ≤ i) (hi : i < s.length) :
    ν ((letters (q.map (shift c d) ++ survivors s q)).take
      (q.length + (i - cursor (letters s) (letters q)) + 1)) = ν ((letters s).take (i+1)) := by
  have e : letters (q.map (shift c d) ++ survivors s q) =
      WordPrice.join (letters s) (letters (q.map (shift c d))) := by
    rw [WordPrice.join, cursor_shell hs, survivors]
    simp only [letters, List.map_append, List.map_drop]
  rw [e]
  have h := join_boundary (letters s) (letters (q.map (shift c d))) i
    (by rw [cursor_shell hs]; exact hc) (by simpa [letters] using hi)
  rw [cursor_shell hs, show (letters (q.map (shift c d))).length = q.length by simp [letters]] at h
  exact h

end LetterHeight
