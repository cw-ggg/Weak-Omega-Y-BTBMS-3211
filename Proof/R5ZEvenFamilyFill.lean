import R5ZEvenFamilyRows
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5Z.LetterRun R5ZFullWriteY
open R5ZEvenY (recordsAt)
open R5ZEvenBT (weakTrees)
open OmegaY.Normalization.Scale Table Machine

theorem table_size (n : ℕ) : (table n).length = n+4 := by
  simp [table,anchors]

theorem col_two (n : ℕ) : (restore (table n)).cols 2 = (restore anchors).cols 2 := by
  change expandRows (table n) (table n).length 2 = _
  rw [table_size]
  suffices ∀ k, expandRows (table n) (k+3) 2 = (restore anchors).cols 2 from this (n+1)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+3 = (k+3).succ by omega,expandRows,List.range_succ,List.foldl_append,List.foldl_cons,
      List.foldl_nil,setAt,if_neg (by omega)];exact ih

theorem projection (n : ℕ) : project (table n) 3 secondRow 2 = some secondRow := by
  change (((through ((restore (table n)).cols 2) 2 secondRow).map Prod.fst).max?) = _
  rw [col_two];rfl

theorem fill_high (n : ℕ) : fillRow (table n) [entry 3 secondRow] = some (highLine n) := by
  change some (insertRecord (table n) (List.replicate (table n).length none) (entry 3 secondRow)) = _
  rw [table_size,show n+4 = 4+n by omega,List.replicate_add,insertRecord,Outer.entry,ofLex_toLex]
  dsimp only
  rw [List.mapIdx_append,highLine]
  apply congrArg some
  apply congrArg₂ List.append
  · change [some ground,some secondRow,max none (project (table n) 3 secondRow 2),some secondRow] = _
    rw [projection];rfl
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_mapIdx,List.length_replicate,List.getElem_replicate]
  rw [if_neg (by omega),if_neg (by omega)]

theorem filled (n : ℕ) : fill (recordsAt 3 n) = some (table n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : recordsAt 3 (n+1) = recordsAt 3 n ++ [[entry 3 secondRow]] := by
      rw [recordsAt,recordsAt,List.replicate_succ',List.cons_append]
    have v : table (n+1) = table n ++ [highLine n] := by
      simp only [table,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
    rw [e,v,fill,List.foldlM_append,←fill,ih,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons]
    simp only [fill_high,Option.bind_eq_bind,Option.pure_def,Option.bind_some,List.foldlM_nil]

theorem rendered (n : ℕ) : R5ZEvenY.render 3 (weakTrees n) = some (recordsAt 3 n) :=
  R5ZEvenY.rendered 3 n

theorem written (n : ℕ) : R5ZEvenY.writeY (weakTrees n) = some (head n) ∧
    R5ZEvenY.writeOriginal (weakTrees n) = some (original n) := by
  have e : R5ZEvenY.writeY (weakTrees n) = some (head n) := by
    rw [R5ZEvenY.writeY,rendered,Option.bind_some,filled,Option.map_some,(physical n).2];rfl
  exact ⟨e,by rw [R5ZEvenY.writeOriginal,e,Option.bind_some,(external n).2.2.2.2]⟩
end R5ZEvenFamily
