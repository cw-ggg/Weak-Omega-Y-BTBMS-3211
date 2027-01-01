import R5ZSelfReadYScan
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReadY
open OmegaY.Normalization.Scale R5Z R5Z.Fee R5Z.Failure.FeeStar R5ZStableScanY
open R5ZFullReadY (Book atCol Fees Cost deltaFee less sweep)
variable {b : Book} {i j m d : ℕ} {l h : Addr}

/-- 发出点到当前列之间可以有任意多列，只须此完整地址未被重新发出。 -/
theorem latest (a : 3 ≤ j) (v : j ≤ i) (p : issued (atCol b j) l = some (h,m))
    (gap : ∀ k, j < k → k ≤ i → issued (atCol b k) l = none) :
    cover b i l = some (j,h,m) := by
  apply covered.mpr
  refine ⟨(List.range' (j+1) (i-j)).reverse,(List.range' 3 (j-3)).reverse,?_,p,?_⟩
  · rw [show i-2 = (j-3+1)+(i-j) by omega,←List.range'_append_1,List.range'_1_concat,
      List.reverse_append,List.reverse_append,show 3+(j-3+1) = j+1 by omega,show 3+(j-3) = j by omega]
    rfl
  intro k z
  obtain ⟨_,_⟩ := List.mem_range'_1.mp (List.mem_reverse.mp z)
  exact gap k (by omega) (by omega)

/-- 任何前后段的同父中途换父都在最后一次处切开，索引按原行从 0 编。 -/
theorem turn_at {pre block tail : List Row} {x : Row}
    (fresh : (l,m) ∉ pre) (same : ∀ a ∈ block, a.2 = m)
    (older : x.2 < m) (high : 0 < h.deg) (short : block.length+1 < d) :
    turn (pre ++ (l,m) :: (block ++ [(h,m)]) ++ x::tail) l m d =
      some (h.deg,pre.length+1+block.length) := by
  let test : Row → Bool := fun a => a.2 == m
  have cut : ((block ++ [(h,m)]) ++ x::tail).takeWhile test = block ++ [(h,m)] := by
    rw [List.takeWhile_append_of_pos]
    · simp [test,older.ne]
    intro a ha
    rcases List.mem_append.mp ha with k|k
    · exact beq_iff_eq.mpr (same _ k)
    obtain rfl := List.mem_singleton.mp k
    simp [test]
  rw [List.append_assoc,List.cons_append]
  dsimp only [turn]
  rw [List.idxOf_append_of_notMem fresh,List.idxOf_cons_self,Nat.add_zero,
    ←List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero,cut,List.getLast?_concat]
  simp [guard,high,short]
  rw [if_pos (by omega)];rfl

/-- 一次组不能从更小的正次转父。 -/
theorem no_turn (r : List Row) (l : Addr) (m : ℕ) : turn r l m 1 = none := by
  dsimp only [turn]
  generalize (r.drop _).takeWhile _ = part
  cases part with
  | nil => rfl
  | cons a u => simp [guard]

/-- 同父的任意低价前段被 Δ 消去，任意后段继续使用归约后的栈。 -/
theorem discard {xs : Fees} (a : ∀ x ∈ xs, x.1 = i ∧ x.2.1 = 0) (ys : Fees) :
    group Prod.fst (fun u v : ℕ × Cost => less u.2 v.2) ((xs ++ [deltaFee i]) ++ ys) =
    group Prod.fst (fun u v : ℕ × Cost => less u.2 v.2) (deltaFee i :: ys) := by
  change (((xs ++ [deltaFee i]) ++ ys).foldl R5ZFullReadY.step []).reverse = _
  have s : (xs ++ [deltaFee i]).foldl R5ZFullReadY.step [] = [deltaFee i] := sweep a 0
  rw [List.foldl_append,s];rfl
end R5ZSelfReadY
