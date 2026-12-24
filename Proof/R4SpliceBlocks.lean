import LetterBridge

/-! Literal indexing of all the copies produced by the final ordinary step. -/
set_option autoImplicit false
namespace R4Splice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open LetterHeight LetterBridge WordPrice
open WeakE.Cover (Reads slide)

variable {x c L n j b i k : Nat} {Q s t : Row} {body : List Column} {base out : Expr}

def copies (c L : Nat) (Q t : Row) (body : List Column) (j n : Nat) :=
  (List.range' j n).flatMap (LetterHeight.block c L Q t body)

theorem copies_length (gap : body.length + 1 = L) :
    (copies c L Q t body j n).length = n * L := by
  induction n generalizing j with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, List.range'_succ, List.flatMap_cons, List.length_append, ← copies, ih,
      LetterHeight.block, List.length_cons, List.length_map, gap, Nat.succ_mul, Nat.add_comm]

theorem copies_get (gap : body.length + 1 = L) (hb : b < n) (hk : k < L) :
    (copies c L Q t body 0 n)[b*L+k]? = (LetterHeight.block c L Q t body b)[k]? := by
  have r : List.range' 0 n = List.range' 0 b ++ b :: List.range' (b+1) (n-b-1) := by
    have h := List.range'_append (s := 0) (m := b) (n := n-b-1+1) (step := 1)
    rw [show b + (n-b-1+1) = n by omega, Nat.one_mul, Nat.zero_add, List.range'_succ] at h
    exact h.symm
  rw [copies, r, List.flatMap_append, ← copies, List.getElem?_append_right
    (by rw [copies_length gap]; omega), copies_length gap, Nat.add_sub_cancel_left,
    List.flatMap_cons, List.getElem?_append_left (by simpa [LetterHeight.block,gap] using hk)]

def seam (c d : Nat) (s Q : Row) : Row := Q.map (shift c d) ++ survivors s Q

/-- The exact seam includes the old donor suffix with its original direct parents. -/
theorem seam_get (width : base.columns.length = x) (span : c + L = x)
    (gap : body.length + 1 = L) (hb : b < n)
    (eq : out.columns = base.columns ++ copies c L Q (survivors s Q) body 0 n) :
    out.columns[x + b*L]? = some (physical (x + b*L) (seam c (b*L) s Q)) := by
  have addr : c + (b+1)*L = x + b*L := by rw [Nat.succ_mul]; omega
  rw [eq, List.getElem?_append_right (by omega), width, Nat.add_sub_cancel_left,
    ← Nat.add_zero (b*L), copies_get gap hb (by omega), LetterHeight.block, List.getElem?_cons_zero,
    addr, Nat.add_zero, seam]

/-- Width and internal addresses need only two physical reads. This part is
independent of the parents of the existential rows returned by `fs_reads`. -/
theorem fs_geometry {donor shell : Column} {w v : List Letter} (past : List Column)
    (decomp : base.columns = past ++ donor :: body) (pos : past.length = c)
    (gap : body.length + 1 = x - c) (left : c < x)
    (hs : Reads c donor w) (hq : Reads x shell v)
    (run : Raw.fs (base.snoc (shell.snoc (c+1) .nil)) n = some out) :
    out.columns.length = x + n*(x-c) ∧
    (∀ i, i < x → out.columns[i]? = base.columns[i]?) ∧
    ∀ b, b < n → ∀ i, c < i → i < x → out.columns[slide x c (b+1) i]? =
      (base.columns[i]?).map (raiseColumn (c+1) ((b+1)*(x-c))) := by
  have len : base.columns.length = x := by
    rw [decomp, List.length_append, List.length_cons, pos]; omega
  have span : c + (x-c) = x := by omega
  obtain ⟨s,Q,_,_,_,_,eq⟩ := fs_reads past body decomp pos gap hs (span.symm ▸ hq) n
  have cols := congrArg Expr.columns (Option.some.inj (run.symm.trans eq))
  rw [TBMSY.Band.list_columns, ← copies] at cols
  refine ⟨by rw [cols, List.length_append, copies_length gap, len], ?_, ?_⟩
  · intro i hi
    rw [cols, List.getElem?_append_left (by omega)]
  intro b hb i hc hi
  let k := i - c - 1
  have idx : i - c = k + 1 := by unfold k; omega
  have addr : slide x c (b+1) i = x + (b*(x-c) + (k+1)) := by
    change bump c ((b+1)*(x-c)) i = _
    rw [bump, if_neg (by omega), Nat.succ_mul]; omega
  rw [cols, addr, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
    copies_get gap hb (by omega), LetterHeight.block, List.getElem?_cons_succ, List.getElem?_map,
    decomp, List.getElem?_append_right (by omega), pos, idx, List.getElem?_cons_succ]

private theorem shift_zero (c : Nat) : shift c 0 = id := by
  funext h
  have hb : bump c 0 = id := by funext v; simp [bump]
  have hm : move c 0 h.2 = h.2 := by
    cases h.2 using WithBot.recBotCoe with
    | bot => rfl
    | coe a => simp [move, hb]
  exact Prod.ext (congrFun hb h.1) hm

theorem entry_prefix (a p q : List Entry) :
    lexRun ((a ++ p).map entryCmp) (a ++ q) = lexRun (p.map entryCmp) q := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have h : entryCmp x x = .eq := by simp [entryCmp, cmp_eq_iff]
    rw [List.cons_append, List.cons_append, List.map_cons, lexRun, h]; exact ih

/-- At copy zero a surviving donor parent is strictly earlier than the bare
control. If the donor is exhausted the new column is a strict prefix. -/
theorem seam_lt (hs : Readable c s) (Q : Row) (x : Nat) :
    columnCmp (physical x (seam c 0 s Q)) ((physical x Q).snoc (c+1) .nil) = .lt := by
  rw [columnCmp, column_comparators, Column.entries, entries_physical, entries_physical,
    seam, shift_zero, List.map_id, List.map_append, entry_prefix]
  cases h : survivors s Q with
  | nil => rfl
  | cons a t =>
    have mem : a ∈ survivors s Q := by rw [h]; simp
    have hp := hs.parent a (List.mem_of_mem_drop mem)
    have lt : compare (a.1+1) (c+1) = .lt := compare_lt_iff_lt.mpr (by omega)
    simp only [List.map_cons, lexRun, entryCmp, entry, lt]

/-- Direct comparison against the prepared expression at the first seam. -/
theorem copies_lt (hs : Readable c s) (span : c + L = x) (hn : 0 < n)
    (eq : out = Expr.ofColumns (base.columns ++ copies c L Q (survivors s Q) body 0 n)) :
    ExprLt out (base.snoc ((physical x Q).snoc (c+1) .nil)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [eq, copies, List.range'_succ, List.flatMap_cons, LetterHeight.block, List.cons_append,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul, span, Expr.ofColumns, List.foldl_append,
      show base.columns.foldl Expr.snoc .nil = base from Trim.recover _, List.foldl_cons]
    exact lt_after_prefix base _ (seam_lt hs Q x)

#print axioms copies_length
#print axioms copies_get
#print axioms seam_get
#print axioms fs_geometry
#print axioms entry_prefix
#print axioms seam_lt
#print axioms copies_lt
end R4Splice
