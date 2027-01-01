import R5ZHZYCutLetters
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
/- 依 LetterCopy、R4SpliceBlocks 的归纳验证原生复制，含空附高。 -/
open KCheck.UnderK.Second
variable {L : ℕ} {t : Row} {body : List Column} {base out : Expr}
/-- The donor parents remain fixed in `prepend`, and only their heights move. -/
theorem high_entries {u : Nat} {s : Row} (hs : Good u s) (d : Nat) :
    (s.map (entry u)).map (fun h => (h.1, raise (u+1) d h.2)) = s.map (entry (u+d)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro h hh
  simp only [Function.comp_apply, entry, align (hs h hh).2]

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
    exact move_fixed (hs x hx).2 d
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


def copies (c L : Nat) (Q t : Row) (body : List Column) (j n : Nat) :=
  (List.range' j n).flatMap (block c L Q t body)

theorem copies_length (gap : body.length + 1 = L) :
    (copies c L Q t body j n).length = n * L := by
  induction n generalizing j with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.range'_succ, List.flatMap_cons, List.length_append, ← copies, ih,
      block, List.length_cons, List.length_map, gap, Nat.succ_mul, Nat.add_comm]

theorem copies_get (gap : body.length + 1 = L) (hb : b < n) (hk : k < L) :
    (copies c L Q t body 0 n)[b*L+k]? = (block c L Q t body b)[k]? := by
  have r : List.range' 0 n = List.range' 0 b ++ b :: List.range' (b+1) (n-b-1) := by
    have h := List.range'_append (s := 0) (m := b) (n := n-b-1+1) (step := 1)
    rw [show b + (n-b-1+1) = n by omega, Nat.one_mul, Nat.zero_add, List.range'_succ] at h
    exact h.symm
  rw [copies, r, List.flatMap_append, ← copies, List.getElem?_append_right
    (by rw [copies_length gap]; omega), copies_length gap, Nat.add_sub_cancel_left,
    List.flatMap_cons, List.getElem?_append_left (by simpa [block,gap] using hk)]

def seam (c d : Nat) (s Q : Row) : Row := Q.map (shift c d) ++ survivors s Q

/-- The exact seam includes the old donor suffix with its original direct parents. -/
theorem seam_get (width : base.columns.length = x) (span : c + L = x)
    (gap : body.length + 1 = L) (hb : b < n)
    (eq : out.columns = base.columns ++ copies c L Q (survivors s Q) body 0 n) :
    out.columns[x + b*L]? = some (physical (x + b*L) (seam c (b*L) s Q)) := by
  have addr : c + (b+1)*L = x + b*L := by rw [Nat.succ_mul]; omega
  rw [eq, List.getElem?_append_right (by omega), width, Nat.add_sub_cancel_left,
    ← Nat.add_zero (b*L), copies_get gap hb (by omega), block, List.getElem?_cons_zero,
    addr, Nat.add_zero, seam]


/-- Every index after the old prefix is a seam or a shifted interior index. -/
theorem position (hc : c < x) (lo : x ≤ i) (hi : i < x+n*(x-c)) :
    ∃ b, b < n ∧ (i = x + b*(x-c) ∨ ∃ k, c < k ∧ k < x ∧ i = slide x c (b+1) k) := by
  let b := (i-x)/(x-c)
  let j := (i-x)%(x-c)
  have hl : 0 < x-c := by omega
  have hb : b < n := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  have hj : j < x-c := Nat.mod_lt _ hl
  have eq : j + b*(x-c) = i-x := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  refine ⟨b,hb,?_⟩
  by_cases z : j = 0
  · exact .inl (by omega)
  refine .inr ⟨c+j,by omega,by omega,?_⟩
  change i = bump c ((b+1)*(x-c)) (c+j)
  rw [bump, if_neg (by omega), Nat.succ_mul]; omega

end R5ZHZYCut
