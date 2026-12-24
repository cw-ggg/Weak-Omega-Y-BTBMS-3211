import R4ValidityCode
import BTBMS.Plan.U2

/-! Shift, relative-key scan and replacement at arbitrary depths. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan BTBMS.Closure TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

theorem bump_eq (r d p : Nat) : bump (r+1) d (p+1) = shiftVal r d p + 1 := by
  unfold bump shiftVal; split_ifs <;> omega

theorem raise_enc (r d : Nat) (e : Forest) : raise (r+1) d (enc e) = enc (shift r d e) := by
  cases e with | node cs =>
  have aux : ∀ c ∈ cs, raiseColumn (r+1) d (col c) = col (Tree.mapCol (shiftVal r d) c) := by
    intro c hc
    apply column_eq
    rw [raised_entries, entries, entries, treeMapCol_eq_map, List.map_map, List.map_map]
    refine List.map_congr_left fun ⟨p,h⟩ hm => ?_
    simp only [Function.comp, raised, cell, bump_eq, raise_enc r d h, shift]
  rw [enc_node, shift, Tree.map, treeMapCols_eq_map, enc_node]
  have copy : ∀ (a : List TBMS.Native.Column), raise (r+1) d (.ofColumns a) =
      Expr.ofColumns (a.map (raiseColumn (r+1) d)) := by
    intro a
    induction a using List.reverseRecOn with
    | nil => rfl
    | append_singleton a x ih =>
      unfold Expr.ofColumns at *
      rw [List.map_append, List.foldl_append, List.foldl_append]
      exact congrArg (fun y => Expr.snoc y (raiseColumn (r+1) d x)) ih
  rw [copy, List.map_map, List.map_map]
  exact congrArg Expr.ofColumns (List.map_congr_left fun _ hc => aux _ hc)
termination_by sizeOf e
decreasing_by
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem hm
  simp at b ⊢; omega

theorem replace_zero (z : Forest) (k : Nat) (e : Forest) :
    replace 0 0 (enc z).columns k (enc e) = enc (replaceAt 0 0 z k e) := by
  induction k generalizing e with
  | zero =>
    obtain ⟨cs⟩ := e
    cases cs using List.reverseRecOn with
    | nil => rw [enc_node, replaceAt, enc_node]; rfl
    | append_singleton cs c =>
      rw [enc_snoc, replace, fixed0, spx_replaceAt_zero, columns, columns, enc_node,
        List.map_append]; rfl
  | succ k ih =>
    obtain ⟨cs⟩ := e
    cases cs using List.reverseRecOn with
    | nil => rw [enc_node, replaceAt, mapLast, enc_node]; rfl
    | append_singleton cs c =>
      cases c using List.reverseRecOn with
      | nil =>
        simp only [replaceAt, mapLast_eq, List.dropLast_concat, List.getLast?_concat,
          Option.map_some, Option.toList_some, shiftVal_zero_fun, treeMapCol_id_fun,
          List.map_id, List.dropLast_nil, List.getLast?_nil, Option.map_none, Option.toList_none,
          List.map_nil, List.append_nil, enc_snoc]
        change replace 0 0 _ _ (.snoc _ .nil) = _
        rw [replace, fixed0]; rfl
      | append_singleton c x =>
        obtain ⟨p,h⟩ := x
        rw [spx_replaceAt_succ, enc_snoc, enc_snoc, col_snoc, col_snoc, replace, fixed0,
          fixedCol, ih]; rfl

private theorem replace_shift (r d : Nat) (z : List TBMS.Native.Column) (k : Nat) (e : Expr) :
    replace r d z k e = replace 0 0 z k (raise r d e) := by
  induction k generalizing e with
  | zero => cases e <;> simp [replace, raise, fixed0]
  | succ k ih =>
    cases e with
    | nil => rfl
    | snoc e c => cases c <;> simp [replace, raise, raiseColumn, fixed0, fixedCol, bump, ih]

theorem replace_enc (r d : Nat) (z : Forest) (k : Nat) (e : Forest) :
    replace (r+1) d (enc z).columns k (enc e) = enc (replaceAt r d z k e) := by
  rw [replace_shift, raise_enc, replace_zero, replaceAt_eq_shift r d]

/-- Raising the left height into the tail coordinate realizes the two marked keys. -/
theorem key_agreement {r t : Nat} (hrt : r ≤ t) (x y : Forest) :
    TBMS.Native.cmp (raise (r+1) (t-r) (enc x)) (enc y) =
      keyCmp (relKey r x) (relKey t y) := by
  rw [raise_enc, compare_enc, ← keyCmp_relKey t]
  have h : relKey t (shift r (t-r) x) = relKey r x := by
    unfold relKey shift
    rw [treeMap_map]
    congr 1
    funext p
    simp only [Function.comp, shiftVal]
    split_ifs <;> simp <;> omega
  rw [h]

def keys (r : Nat) (x : Col) := x.map fun e => relKey r e.2

theorem retain_eq {r t : Nat} (hrt : r ≤ t) (x y : Col) :
    retain (r+1) (t-r) (x.map cell) (y.map cell) =
      (x.drop (scanCount (keys r x) (keys t y))).map cell := by
  match x, y with
  | [], _ => simp [retain]
  | a::xs, [] => simp [retain, scanCount, keys]
  | a::xs, b::ys =>
    have cons (u : Nat) (e : Cell) (es : Col) : keys u (e::es) = relKey u e.2 :: keys u es := rfl
    rw [List.map_cons, List.map_cons, retain, cons, cons, scanCount]
    simp only [show (cell a).2 = enc a.2 from rfl, show (cell b).2 = enc b.2 from rfl,
      key_agreement hrt]
    cases keyCmp (relKey r a.2) (relKey t b.2) with
    | lt => exact retain_eq hrt xs (b::ys)
    | eq => exact retain_eq hrt xs ys
    | gt => exact retain_eq hrt (a::xs) ys
termination_by x.length + y.length

#print axioms raise_enc
#print axioms replace_enc
#print axioms key_agreement
#print axioms retain_eq
end R4Validity
