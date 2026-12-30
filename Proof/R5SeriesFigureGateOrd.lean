import R5SeriesFigureWindow

/-! 裸双头 (r,0) 之下，第一头为 r 的更小列只有裸单头 r。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Here State change Bare prior)
open R5PointAnchor (bare)
open Grid (dbl)
open TBMS.Native
open R4Validity (col cell enc Col)
variable {p q t : Data} {K i j N r n : ℕ} {a b : Column} {cs ds : List Column}

theorem strip (xs : List Column) (h : prior (xs ++ cs) (xs ++ ds)) : prior cs ds := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.cons_append,List.cons_append,All.prior,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl] at h
    exact ih h

theorem last (e : cs.take i = ds.take i) (l : cs[i]? = some a) (v : ds[i]? = some b)
    (u : ds.length = i+1) (h : prior cs ds) : columnCmp a b = .lt := by
  rw [All.split l,All.split v,List.drop_eq_nil_of_le u.le,e] at h
  have t := strip _ h
  rw [All.prior,List.map_cons,lexRun] at t
  cases m : columnCmp a b with
  | lt => rfl
  | gt => rw [m] at t;contradiction
  | eq => rw [m] at t;cases f : cs.drop (i+1) <;> rw [f] at t <;> contradiction

theorem low_entry (c : R4Validity.Cell) : entryCmp (cell c) (1,.nil) ≠ .lt := by
  obtain ⟨r,x⟩ := c
  cases r with
  | zero =>
    change TBMS.Native.cmp (enc x) .nil ≠ .lt
    rw [TBMS.Native.cmp,expr_comparators]
    cases (enc x).columns <;> simp [lexRun,Expr.columns]
  | succ r =>
    simp [entryCmp,cell,Nat.compare_eq_gt.mpr (by omega : 1 < r+1+1)]

theorem no_tail (xs : List R4Validity.Cell) :
    lexRun (xs.map (entryCmp ∘ cell)) [(1,.nil)] = .lt → xs = [] := by
  cases xs with
  | nil => exact fun _ => rfl
  | cons x xs =>
    intro e
    rw [List.map_cons,lexRun,Function.comp_apply] at e
    cases u : entryCmp (cell x) (1,.nil) with
    | lt => exact (low_entry x u).elim
    | gt => rw [u] at e;contradiction
    | eq => rw [u] at e;cases xs <;> contradiction

theorem under_dbl (c : Col) (h : columnCmp (col c) (dbl r 0) = .lt) :
    col c = bare (r+1) ∨ columnCmp (col c) (bare (r+1)) = .lt := by
  simp only [columnCmp,column_comparators,R4Validity.entries,Grid.dbl,bare,Column.entries,
    List.nil_append,List.cons_append,List.map_map] at h ⊢
  cases c with
  | nil => exact .inr rfl
  | cons x xs =>
    rw [List.map_cons,lexRun,Function.comp_apply] at h
    cases e : entryCmp (cell x) (r+1,.nil) with
    | lt => right;rw [List.map_cons,lexRun,Function.comp_apply,e]
    | gt => rw [e] at h;contradiction
    | eq =>
      rw [e] at h
      obtain rfl := no_tail xs h
      left
      have b : cell x = (r+1,.nil) := by
        rw [entryCmp] at e
        split at e
        · next h => exact Prod.ext (compare_eq_iff_eq.mp h) ((cmp_eq_iff _ _).mp e)
        contradiction
      rw [col,List.map_cons,b,List.map_nil];rfl

theorem under_first (c : Col) (h : columnCmp (col c) (bare 1) = .lt) : col c = .nil := by
  simp only [columnCmp,column_comparators,R4Validity.entries,bare,Column.entries,
    List.nil_append,List.map_map] at h
  rw [no_tail c h];rfl

end R5Series.Figure.Gate
