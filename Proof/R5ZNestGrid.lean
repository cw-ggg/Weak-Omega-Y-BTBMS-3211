import R5ZNestGridNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY
open R5ZZoneYRun (fullHead)
open R5ZStableEntryY (outerStop ystop)
open R5ZEvenY (realRow readEven readSpine undo startCells)
open OmegaY.Normalization.Scale Table

theorem real (n : ℕ) : ((grid n).drop 5).all realRow = true := by
  change (realRow (startCells ++ [some (bare 4 0)]) &&
    ((List.range n).map high).all realRow) = true
  rw [Bool.and_eq_true,List.all_eq_true]
  refine ⟨rfl,?_⟩
  intro x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem undo_high (i : ℕ) : undo 4 ((high i).drop 4) = R5ZEvenFamily.highLine i := by
  change some ground :: some secondRow ::
    ([some secondRow,some secondRow] ++ List.replicate i none).map
      (Option.map (Addr.map (R5ZEvenY.unplace 4))) = _
  rw [List.map_append,List.map_replicate];rfl

theorem spine_back (n : ℕ) :
    readSpine 4 (((grid n).drop 5).map (List.drop 4)) = R5ZEvenFamily.original n := by
  rw [←(R5ZEvenFamily.physical n).2,readSpine]
  apply congrArg LetterRun.decode
  change R5ZFullWriteY.anchors ++ (R5ZEvenFamily.rootLine ::
    (((List.range n).map high).map (List.drop 4)).map (undo 4)) = _
  rw [R5ZEvenFamily.table,List.append_assoc,List.map_map,List.map_map]
  simp only [Function.comp_def,undo_high];rfl

theorem span (n : ℕ) : let y := fullHead (head n)
    outerStop y 3 = 4 ∧ ystop y 3 = y.length ∧ ystop y 4 = y.length := by
  intro y
  have h (m : ℕ) (l : m < 28) : (List.replicate n (28 : ℕ)).takeWhile (· > m) = List.replicate n 28 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,l,ih]
  refine ⟨by rw [outerStop,if_pos (by rfl)],?_,?_⟩
  · change 4 + (13 :: 20 :: (List.replicate n (28 : ℕ)).takeWhile (· > 8)).length = _
    rw [h _ (by decide)]
    simp [y,fullHead,head];omega
  change 5 + (20 :: (List.replicate n (28 : ℕ)).takeWhile (· > 13)).length = _
  rw [h _ (by decide)]
  simp [y,fullHead,head];omega

theorem read (n : ℕ) : readEven (head n) = some (trees n) := by
  obtain ⟨a,b,c⟩ := span n
  unfold readEven
  simp only [a,b,c,beq_self_eq_true,physical,real,spine_back]
  rfl
end R5ZNestGrid
