import R5ZNestWriteRender
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZNestWrite
open R5Z R5Z.Fee R5Z.Outer R5Z.LetterRun R5ZFullWriteY
open R5ZEvenY (extendedTable startCells)
open OmegaY.Normalization.Scale Table Machine

def high (k : ℕ) : Line := startCells ++ [some secondRow,some secondRow] ++ List.replicate k none

def grid (n : ℕ) : Grid := extendedTable false ++ (List.range n).map high

theorem grid_size (n : ℕ) : (grid n).length = 6+n := by
  rw [grid,List.length_append,List.length_map,List.length_range];rfl

theorem grid_step (n : ℕ) : grid (n+1) = grid n ++ [high n] := by
  simp only [grid,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]

theorem col_four (n : ℕ) : (restore (grid n)).cols 4 = (restore (extendedTable false)).cols 4 := by
  change expandRows (grid n) (grid n).length 4 = _
  rw [grid_size,Nat.add_comm]
  suffices ∀ k, expandRows (grid n) (k+6) 4 = (restore (extendedTable false)).cols 4 from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+6 = (k+6).succ by omega,expandRows,List.range_succ,List.foldl_append,List.foldl_cons,
      List.foldl_nil,setAt,if_neg (by omega)];exact ih

theorem projection (n : ℕ) : project (grid n) 5 secondRow 4 = some secondRow := by
  change (((through ((restore (grid n)).cols 4) 4 secondRow).map Prod.fst).max?) = _
  rw [col_four];rfl

theorem fill_high (n : ℕ) : fillRow (grid n) [entry 5 secondRow] = some (high n) := by
  change some (insertRecord (grid n) (List.replicate (grid n).length none) (entry 5 secondRow)) = _
  rw [grid_size,List.replicate_add,insertRecord,Outer.entry,ofLex_toLex]
  dsimp only
  rw [List.mapIdx_append,high]
  apply congrArg some
  apply congrArg₂ List.append
  · change [some ground,some secondRow,some secondRow,some secondRow,
        max none (project (grid n) 5 secondRow 4),some secondRow] = _
    rw [projection];rfl
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_mapIdx,List.length_replicate,List.getElem_replicate]
  rw [if_neg (by omega),if_neg (by omega)]

theorem filled (n : ℕ) : fill (records n) = some (grid n) := by
  induction n with
  | zero => exact R5ZEvenY.extended_fill false
  | succ n ih =>
    have e : records (n+1) = records n ++ [[entry 5 secondRow]] := by
      simp only [records,List.replicate_succ',List.append_assoc]
    rw [e,grid_step,fill,List.foldlM_append,←fill,ih,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons]
    simp only [fill_high,Option.bind_eq_bind,Option.pure_def,Option.bind_some,List.foldlM_nil]

theorem rendered_filled (n : ℕ) :
    (R5ZEvenY.render 3 [R5ZEvenY.host [] [R5ZEvenY.childOf (R5ZEvenFamily.original n)]]).bind fill =
      some (grid n) := by rw [rendered,Option.bind_some,filled]
end R5ZNestWrite
