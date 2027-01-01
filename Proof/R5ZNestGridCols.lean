import R5ZNestGridDef
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid cells)
open OmegaY.Normalization.Scale Table Machine
open R5ZEvenY (extendedTable)

theorem size (n : ℕ) : (grid n).length = n+6 := by
  rw [grid,List.length_append,List.length_map,List.length_range,Nat.add_comm];rfl

theorem succ (n : ℕ) : grid (n+1) = grid n ++ [high n] := by
  rw [grid,grid,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]

def baseCols := (restore (extendedTable true)).cols

theorem expand_high (M : Mat) (a : ∀ i < 6, M i = baseCols i) (k : ℕ) :
    expandLine M (k+6) (high k) = baseCols 6 := by
  rw [Nat.add_comm,expandLine,List.range_add,List.flatMap_append]
  have e (i : ℕ) (h : 6 ≤ i) : (high k)[i]?.getD none = none := by
    rw [high,List.getElem?_append_right (by exact h),List.getElem?_replicate]
    split <;> rfl
  conv_lhs =>
    rhs
    equals [] =>
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      rw [e _ (by omega)]
  rw [List.append_nil]
  change _ = expandLine baseCols 6 (high 0)
  unfold expandLine
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have l := List.mem_range.mp hi
  rw [a i l,high,high,List.getElem?_append_left (by exact l)];rfl

theorem prefix_expand (g : Grid) (c : Line) (m : ℕ) (u : m ≤ g.length) :
    expandRows (g ++ [c]) m = expandRows g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [expandRows,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.getElem?_append_left (show m < g.length from u)]
    unfold expandRows at ih
    rw [ih (by omega)]

theorem restore_step (n : ℕ) : (restore (grid (n+1))).cols =
    setAt (restore (grid n)).cols (n+6) (expandLine (restore (grid n)).cols (n+6) (high n)) := by
  change expandRows _ (grid (n+1)).length = _
  rw [size,show n+1+6 = (n+6).succ by omega,succ]
  unfold expandRows
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have a := prefix_expand (grid n) (high n) (n+6) (by rw [size])
  unfold expandRows at a
  rw [a,List.getElem?_append_right (by rw [size]),size,Nat.sub_self]
  simp only [restore,expandRows,size];rfl

theorem cols (n j : ℕ) (h : j < n+6) : (restore (grid n)).cols j = baseCols (min j 6) := by
  induction n generalizing j with
  | zero =>
    rw [min_eq_left (by omega)]
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | succ n ih =>
    rw [restore_step,setAt]
    split
    next e =>
      rw [e,min_eq_right (by omega)]
      apply expand_high
      intro i a; rw [ih _ (by omega),min_eq_left (by omega)]
    exact ih _ (by omega)

def model (j : ℕ) := (baseCols j).reverse

theorem cells_at (n j : ℕ) (h : j < n+6) : cells (grid n) j = model (min j 6) := by
  rw [cells,size,if_pos h,cols n j h,model]

theorem low (n j : ℕ) (h : j < 6) : cells (grid n) j = model j := by
  rw [cells_at _ _ (by omega),min_eq_left h.le]

theorem row_high (k : ℕ) : (List.range (k+6)).map (strength (baseCols 6)) = high k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : strength (baseCols 6) (k+6) = none := by
      rw [strength,List.filter_eq_nil_iff.mpr]
      · rfl
      intro p m
      have h : ∀ p ∈ baseCols 6, p.2 < 6 := by decide +kernel
      have := h p m
      simp only [decide_eq_true_eq];omega
    rw [show k+1+6 = (k+6).succ by omega,List.range_succ,List.map_append,ih,List.map_singleton,
      a,high,high,List.replicate_succ',List.append_assoc]

theorem exact_rows (n : ℕ) : rows (restore (grid n)) = grid n := by
  change (List.range (grid n).length).map (fun j => (List.range j).map (strength ((restore (grid n)).cols j))) = _
  have e := List.map_congr_left (l:=List.range (n+6)) (fun i m =>
    congrArg (fun c => (List.range i).map (strength c)) (cols n i (List.mem_range.mp m)))
  rw [size,e,Nat.add_comm,List.range_add,List.map_append,grid]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_apply]
  rw [min_eq_right (by omega),Nat.add_comm,row_high]
end R5ZNestGrid
