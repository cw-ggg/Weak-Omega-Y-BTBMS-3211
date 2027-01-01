import R5ZEvenY
import R5ZEvenBTSwap
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5ZStableScanY R5ZStableEntryY R5ZZoneYRun
open R5ZEvenBT (weakTrees)
open R5Series.Figure.Affine (num)

def head (n : ℕ) : Y := 4 :: 8 :: List.replicate n 13
def original (n : ℕ) : Y := fullHead (head n)

theorem length (n : ℕ) : (original n).length = n+4 := by simp [original,fullHead,head]

theorem span (n : ℕ) : ystop (original n) 3 = n+4 := by
  have h : (List.replicate n (13 : ℕ)).takeWhile (· > 8) = List.replicate n 13 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  change 4 + ((List.replicate n (13 : ℕ)).takeWhile (· > 8)).length = _
  rw [h,List.length_replicate,Nat.add_comm]

theorem cut (n : ℕ) : outerStop (original n) 3 = 4 := by rw [outerStop,if_pos (by rfl)]

theorem visible (n : ℕ) : visibleRoots (head n) = [3] := by
  have h : roots (head n) = [3] := by
    change scanRoots (original n) 3 (List.length (List.replicate n (13 : ℕ)) + 1 + 1) = _
    rw [List.length_replicate]
    change (if 3 < (original n).length then 3 :: scanRoots (original n) (ystop (original n) 3) (n+1) else []) = _
    rw [length,if_pos (by omega),span]
    change 3 :: (if n+4 < (original n).length then _ else []) = _
    rw [length,if_neg (lt_irrefl _)]
  have k : omitRoot (head n) 3 = false := by
    simp only [omitRoot,show num (fullHead (head n)) 3 = 8 from rfl,lt_self_iff_false,false_and,decide_false]
  rw [visibleRoots,h];simp [k]

theorem old_reject (n : ℕ) : read (head (n+2)) = none := by
  rw [R5ZStableScanY.read,visible,List.mapM_cons]
  change (child (original (n+2)) 3).bind _ = _
  rw [child,amount,if_pos (by rfl),Option.bind_eq_bind,Option.bind_some,R5ZStableScanY.lower,
    span,cut,if_neg (by omega),if_neg (by intro h;have := h.2.1;omega)]
  rfl

theorem old_read (n : ℕ) : read (head n) = if n ≤ 1 then some (weakTrees n) else none := by
  match n with
  | 0 => exact R5ZStableLineY.eight.2.2.1
  | 1 => exact R5ZStableScanY.actual
  | n+2 => rw [old_reject,if_neg (by omega)]

theorem write_line (n : ℕ) : R5ZStableLineY.writeY (weakTrees n) = some (head n) := by
  change R5ZStableLineY.writeY [R5ZEvenY.root n] = some (4 :: 8 :: List.replicate n 13)
  simpa only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    R5ZEvenY.many [n]
end R5ZEvenFamily
