import R5TriProbeRank
import R5TriAnchor

/-! 一基物理列的同时移植。每一层的空列都用同一出口，裸头严格早于平移范围。 -/
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

structure Move where
  d : ℕ
  z : Column
  ok : z = .nil ∨ ∃ p, p < d ∧ z = .snoc .nil p .nil

namespace Move
variable (u : Move)
mutual
  noncomputable def word : Expr → Expr
    | .nil => .nil
    | .snoc x c => .snoc (word x) (column c)
  noncomputable def cells : Column → Column
    | .nil => .nil
    | .snoc c v h => .snoc (cells c) (v+u.d) (word h)
  noncomputable def column : Column → Column
    | .nil => u.z
    | .snoc c v h => .snoc (cells c) (v+u.d) (word h)
end

noncomputable def cell (a : Entry) : Entry := (a.1+u.d,u.word a.2)

@[simp] theorem word_nil (x : Expr) : u.word x = .nil ↔ x = .nil := by cases x <;> simp [word]
@[simp] theorem cells_nil (c : Column) : u.cells c = .nil ↔ c = .nil := by cases c <;> simp [cells]
theorem cols (x : Expr) : (u.word x).columns = x.columns.map u.column := by
  cases x with
  | nil => rfl
  | snoc x c => simp [word,Expr.columns,cols x]
theorem ents (c : Column) : (u.cells c).entries = c.entries.map u.cell := by
  cases c with
  | nil => rfl
  | snoc c v h => simp [cells,Column.entries,ents c,cell]
theorem listedCells (a : List Entry) : u.cells (.ofEntries a) = .ofEntries (a.map u.cell) := by
  apply column_eq
  rw [ents,TBMS.Geometry.entries_of_list,TBMS.Geometry.entries_of_list]
theorem listedWord (a : List Column) : u.word (.ofColumns a) = .ofColumns (a.map u.column) := by
  apply Scope.cols_inj
  rw [cols,TBMSY.Band.list_columns,TBMSY.Band.list_columns]

theorem bump_eq (r m v : ℕ) : bump (r+u.d) m (v+u.d) = bump r m v + u.d := by
  unfold bump
  split_ifs <;> omega
mutual
  theorem shift (r m : ℕ) (x : Expr) : raise (r+u.d) m (u.word x) = u.word (raise r m x) := by
    cases x with
    | nil => rfl
    | snoc x c => rw [word,raise,shift r m x,shiftColumn r m c,raise,word]
  theorem shiftCells (r m : ℕ) (c : Column) :
      raiseColumn (r+u.d) m (u.cells c) = u.cells (raiseColumn r m c) := by
    cases c with
    | nil => rfl
    | snoc c v h => rw [cells,raiseColumn,shiftCells r m c,shift r m h,bump_eq,raiseColumn,cells]
  theorem shiftColumn (r m : ℕ) (c : Column) :
      raiseColumn (r+u.d) m (u.column c) = u.column (raiseColumn r m c) := by
    cases c with
    | nil =>
      rw [column,raiseColumn,column]
      rcases u.ok with e|⟨p,l,e⟩
      · rw [e,raiseColumn]
      · simp [e,raiseColumn,raise,bump,show p < r+u.d by omega]
    | snoc c v h => rw [column,raiseColumn,shiftCells r m c,shift r m h,bump_eq,raiseColumn,column]
end

private theorem lex {α : Type} (g : α → α) (f : α → α → Ordering) (a b : List α)
    (h : ∀ x ∈ a, ∀ y, f (g x) (g y) = f x y) :
    lexRun ((a.map g).map f) (b.map g) = lexRun (a.map f) b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,lexRun,h x (by simp) y,ih ys (fun z m => h z (by simp [m]))]

private theorem small (p : ℕ) (l : p < u.d) (a : List Entry) (ne : a ≠ []) :
    lexRun [entryCmp (p,.nil)] (a.map u.cell) = .lt ∧
    lexRun ((a.map u.cell).map entryCmp) [(p,.nil)] = .gt := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    have lt : p < x.1+u.d := by omega
    simp [lexRun,cell,entryCmp,compare_lt_iff_lt.mpr lt,compare_gt_iff_gt.mpr lt]
private theorem bound (a : Expr) (c : Column) (m : c ∈ a.columns) : sizeOf c < sizeOf a := by
  cases a with
  | nil => simp [Expr.columns] at m
  | snoc a c' =>
    simp only [Expr.columns,List.mem_append,List.mem_singleton] at m
    rcases m with m|rfl
    · have := bound a c m; simp; omega
    · simp
private theorem lower (c : Column) (x : Entry) (m : x ∈ c.entries) : sizeOf x.2 < sizeOf c := by
  cases c with
  | nil => simp [Column.entries] at m
  | snoc c v h =>
    simp only [Column.entries,List.mem_append,List.mem_singleton] at m
    rcases m with m|rfl
    · have := lower c x m; simp; omega
    · simp

theorem cmp_word (a b : Expr) : cmp (u.word a) (u.word b) = cmp a b := by
  rw [TBMS.Native.cmp,TBMS.Native.cmp,expr_comparators,expr_comparators,cols,cols]
  apply lex
  intro c hc e
  have eq (x : Entry) (m : x ∈ c.entries) (y : Entry) : entryCmp (u.cell x) (u.cell y) = entryCmp x y := by
    have t : compare (x.1+u.d) (y.1+u.d) = compare x.1 y.1 := by
      cases e : compare x.1 y.1 <;> simp_all only [compare_eq_iff_eq, compare_lt_iff_lt, compare_gt_iff_gt, Nat.add_lt_add_iff_right]
    simp only [cell,entryCmp,t,cmp_word x.2 y.2]
  have main : columnCmp (u.cells c) (u.cells e) = columnCmp c e := by
    rw [columnCmp,columnCmp,column_comparators,column_comparators,ents,ents]
    exact lex _ _ _ _ eq
  cases c <;> cases e
  · exact ((columnCmp_eq_iff _ _).mpr rfl).trans ((columnCmp_eq_iff _ _).mpr rfl).symm
  · rename_i d v h
    rcases u.ok with z|⟨p,l,z⟩
    · rw [column,z]; exact main
    · rw [column,z]
      change columnCmp _ (u.cells (.snoc d v h)) = _
      rw [columnCmp,ents,columnCmp,Column.entries,Column.comparators]
      exact (u.small p l (.snoc d v h : Column).entries (by simp [Column.entries])).1.trans
        (by cases d.entries <;> rfl)
  · rename_i d v h
    rcases u.ok with z|⟨p,l,z⟩
    · rw [show u.column .nil = .nil by rw [column,z]]; exact main
    · rw [show u.column .nil = .snoc .nil p .nil by rw [column,z]]
      change columnCmp (u.cells (.snoc d v h)) _ = _
      rw [columnCmp,column_comparators,ents,columnCmp,column_comparators,Column.entries]
      exact (u.small p l (.snoc d v h : Column).entries (by simp [Column.entries])).2.trans
        (by rw [Column.entries]; cases d.entries <;> rfl)
  · exact main
termination_by sizeOf a
decreasing_by exact lt_trans (lower c x m) (bound a c hc)
end Move
end R5PointAnchor
