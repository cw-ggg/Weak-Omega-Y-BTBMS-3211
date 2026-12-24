import WeakWindow
import BTBMS.Plan.U1

/-! Convert the locked zero-based forests to the one-based snoc syntax.
The order comparison holds on all forests, before any generation hypotheses. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Scan TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

abbrev Col := BTBMS.Column
abbrev Cell := Nat × Forest

def enc : Forest → Expr
  | .node cs => Expr.ofColumns (cs.map fun c =>
      TBMS.Native.Column.ofEntries (c.map fun x => (x.1 + 1, enc x.2)))

decreasing_by
  rename_i h1 h2
  have a := List.sizeOf_lt_of_mem h1
  have b := List.sizeOf_lt_of_mem h2
  cases x; simp at b ⊢; omega

def cell (x : Cell) : Entry := (x.1 + 1, enc x.2)
def col (c : Col) : TBMS.Native.Column := .ofEntries (c.map cell)

theorem enc_node (cs : List Col) : enc (.node cs) = Expr.ofColumns (cs.map col) := by
  rw [enc]; rfl

theorem columns (e : Forest) : (enc e).columns = e.cols.map col := by
  cases e; rw [enc_node, TBMSY.Band.list_columns]; rfl

theorem entries (c : Col) : (col c).entries = c.map cell := by
  exact TBMS.Geometry.entries_of_list _

theorem enc_empty : enc Tree.empty = .nil := by rw [Tree.empty, enc_node]; rfl

theorem enc_nil (e : Forest) : enc e = .nil ↔ e.cols = [] := by
  constructor
  · intro h
    have := columns e
    rw [h] at this
    simpa [Expr.columns] using this.symm
  · cases e with | node cs => intro h; change cs = [] at h; subst cs; exact enc_empty

theorem col_nil (c : Col) : col c = .nil ↔ c = [] := by
  constructor
  · intro h
    have := entries c
    rw [h] at this
    simpa [TBMS.Native.Column.entries] using this.symm
  · rintro rfl; rfl

theorem enc_snoc (cs : List Col) (c : Col) :
    enc (.node (cs ++ [c])) = (enc (.node cs)).snoc (col c) := by
  rw [enc_node, enc_node, List.map_append, Expr.ofColumns, List.foldl_append]; rfl

theorem col_snoc (c : Col) (v : Nat) (h : Forest) :
    col (c ++ [(v,h)]) = (col c).snoc (v+1) (enc h) := by
  apply column_eq
  rw [TBMS.Native.Column.entries, entries, entries, List.map_append]; rfl

mutual
  theorem compare_enc (x y : Forest) :
      TBMS.Native.cmp (enc x) (enc y) = Tree.cmp compare x y := by
    match x, y with
    | .node a, .node b =>
      rw [TBMS.Native.cmp, expr_comparators, columns, columns, Tree.cmp]
      exact compare_cols a b
  theorem compare_cols (a b : List Col) :
      lexRun ((a.map col).map columnCmp) (b.map col) = Tree.cmpCols compare a b := by
    match a,b with
    | [], [] | [], _::_ | _::_, [] => rfl
    | x::xs, y::ys =>
      rw [List.map_cons, List.map_cons, List.map_cons, lexRun, Tree.cmpCols,
        compare_cols xs ys, columnCmp, column_comparators, entries, entries, compare_col x y]
      cases Tree.cmpCol compare x y <;> rfl
  theorem compare_col (a b : Col) :
      lexRun ((a.map cell).map entryCmp) (b.map cell) = Tree.cmpCol compare a b := by
    match a,b with
    | [], [] | [], _::_ | _::_, [] => rfl
    | (p,h)::xs, (q,k)::ys =>
      rw [List.map_cons, List.map_cons, List.map_cons, lexRun, Tree.cmpCol, compare_col xs ys]
      have e : compare (p+1) (q+1) = compare p q := by
        rcases Nat.lt_trichotomy p q with l|rfl|l
        · rw [Nat.compare_eq_lt.mpr l, Nat.compare_eq_lt.mpr (by omega)]
        · simp
        · rw [Nat.compare_eq_gt.mpr l, Nat.compare_eq_gt.mpr (by omega)]
      simp only [entryCmp, cell, compare_enc h k, e]
      cases compare p q <;> cases Tree.cmp compare h k <;> rfl
end

theorem lt_iff (x y : Forest) : ExprLt (enc x) (enc y) ↔ x < y := by
  rw [ExprLt, compare_enc]; rfl

theorem enc_injective : Function.Injective enc := by
  intro x y h
  exact le_antisymm (not_lt.mp (fun h' => (irrefl _ : ¬ExprLt (enc y) (enc y))
    (h ▸ (lt_iff y x).mpr h'))) (not_lt.mp (fun h' => (irrefl _ : ¬ExprLt (enc y) (enc y))
    (h ▸ (lt_iff x y).mpr h')))

private theorem enc_branch (i m : Nat) :
    enc (.node [branch i m]) = stair (i+1) (m+1) := by
  induction m generalizing i with
  | zero =>
    rw [branch, enc_node]
    change Expr.snoc .nil (.snoc .nil (i+1) (enc Tree.empty)) = _
    rw [enc_empty]; rfl
  | succ m ih =>
    rw [branch, enc_node]
    change Expr.snoc .nil (.snoc .nil (i+1) (enc (.node [branch (i+1) m]))) = _
    rw [ih]; rfl

theorem enc_seed (m : Nat) : enc (seed m) = limitChild m := by
  cases m with
  | zero => rw [seed, enc_node]; rfl
  | succ m =>
    rw [seed, limitChild, ← enc_branch 0 m, enc_node, enc_node]; rfl

#print axioms compare_enc
#print axioms lt_iff
#print axioms enc_injective
#print axioms enc_seed
end R4Validity
