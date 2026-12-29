import R5SeriesOrd

/-! 紧邻前缀末列的出口。沿用 `R5PointAnchorMove` 的递归，
只对正的切根证明平移交换，比较仅用于标准式的附高。 -/
set_option autoImplicit false
namespace R5Series
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope

structure Exit where
  d : ℕ

namespace Exit
variable (u : Exit)

noncomputable def z (u : Exit) := R5PointAnchor.bare u.d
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
  theorem shift {r : ℕ} (pr : 0 < r) (m : ℕ) (x : Expr) : raise (r+u.d) m (u.word x) = u.word (raise r m x) := by
    cases x with
    | nil => rfl
    | snoc x c => rw [word,raise,shift pr m x,shiftColumn pr m c,raise,word]
  theorem shiftCells {r : ℕ} (pr : 0 < r) (m : ℕ) (c : Column) :
      raiseColumn (r+u.d) m (u.cells c) = u.cells (raiseColumn r m c) := by
    cases c with
    | nil => rfl
    | snoc c v h => rw [cells,raiseColumn,shiftCells pr m c,shift pr m h,bump_eq,raiseColumn,cells]
  theorem shiftColumn {r : ℕ} (pr : 0 < r) (m : ℕ) (c : Column) :
      raiseColumn (r+u.d) m (u.column c) = u.column (raiseColumn r m c) := by
    cases c with
    | nil =>
      rw [column,raiseColumn,column]
      simp [z,R5PointAnchor.bare,raiseColumn,raise,bump,show u.d < r+u.d by omega]
    | snoc c v h => rw [column,raiseColumn,shiftCells pr m c,shift pr m h,bump_eq,raiseColumn,column]
end


def Inner (e : Expr) := ∃ A k i, OK A k i e ∧ 0 < k

def Clean (es : List Entry) := ∀ e ∈ es, Inner e.2

def Good (x : Expr) := ∀ c ∈ x.columns, Clean c.entries

theorem ok_good {x : Expr} {A k i} (q : OK A k i x) : Good x := by
  induction q with
  | nil => simp [Good,Expr.columns]
  | snoc a _ _ b ih _ =>
    intro c m
    rw [Expr.columns,List.mem_append,List.mem_singleton] at m
    rcases m with m|rfl
    · exact ih _ m
    intro e y;exact ⟨_,_,_,b e y,Nat.succ_pos _⟩

theorem inside {x : Expr} (h : Inner x) : u.word x = (R5PointAnchor.free u.d).word x := by
  obtain ⟨_,_,_,o,l⟩ := h
  induction o with
  | nil => rfl
  | @snoc A k i b c _ host _ _ ih sub =>
    have ne : c ≠ .nil := by intro e;subst c;exact (not_le.mpr l) host
    have eq : u.column c = u.cells c := by cases c <;> first | contradiction | rfl
    have eq' : (R5PointAnchor.free u.d).column c = (R5PointAnchor.free u.d).cells c := by cases c <;> rfl
    rw [word,R5PointAnchor.Move.word,ih l,eq,eq']
    apply congrArg (Expr.snoc _);apply column_eq;rw [ents,R5PointAnchor.Move.ents]
    refine List.map_congr_left fun e m => ?_
    rw [cell,R5PointAnchor.Move.cell,sub e m (Nat.succ_pos _)];rfl

theorem clean_cons {e : Entry} {l : List Entry} : Clean (e::l) ↔ Inner e.2 ∧ Clean l := by
  simp [Clean]

theorem clean_end {x : Expr} {c : Column} {v : ℕ} {a : Expr}
    (g : Good (x.snoc (c.snoc v a))) : Clean c.entries ∧ Inner a := by
  have b := g _ (by rw [Expr.columns];exact List.mem_append.mpr (.inr (List.mem_singleton_self _)))
  rw [Column.entries] at b
  exact ⟨fun e m => b e (List.mem_append.mpr (.inl m)),b (v,a) (by simp)⟩

theorem focus_clean {x : Expr} (g : Good x) {k : ℕ} {p : Focus} (v : locate k x = some p) :
    Clean p.below.entries := by
  cases x with
  | nil => simp [locate] at v
  | snoc x c =>
    cases c with
    | nil => simp [locate] at v
    | snoc c t a =>
      obtain ⟨b,i⟩ := clean_end g
      rw [locate] at v
      split at v
      · next q l =>
        obtain rfl := Option.some.inj v
        obtain ⟨_,_,_,r,_⟩ := i
        exact focus_clean (p:=q) (ok_good r) l
      obtain rfl := Option.some.inj v;exact b
termination_by sizeOf x

end Exit
end R5Series
