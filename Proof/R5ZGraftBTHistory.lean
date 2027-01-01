import R5ZGraftBTOld

/-! 逐列追踪先前的实头与孩子。命中双裸同胞时，整棵旧孩子有足够长的连续复制。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
abbrev chunk (r : ℕ) (d : Forest) := pair 2 :: (rem r d).cols

def History (F : Forest) (es : List Forest) := ∀ j, 2 < j → j < width F →
  (∃ b ds, F.cols.drop j = b::ds ∧ tokens (pair 2) < tokens b) ∨
  ∃ d ∈ es, chunk j d <+: F.cols.drop j

theorem chunk_len (u : DoubleBlock d) (r : ℕ) : (chunk r d).length = width d := by
  have z := R5ZTreeBT.pos u
  rw [chunk,List.length_cons,rem,shift,cols_length_map_E3,Tree.cols,List.length_tail]
  unfold R5ZTreeBT.width at *;omega

theorem History.more (h : History F es) (l : 2 < width F) (u : DoubleBlock d) :
    History (add F (chunk (width F) d)) (es ++ [d]) := by
  intro j g k
  by_cases b : j < width F
  · rw [add,Tree.cols,List.drop_append_of_le_length b.le]
    rcases h j g b with ⟨c,ds,e,t⟩|⟨x,m,e⟩
    · exact .inl ⟨_,_,by rw [e,List.cons_append],t⟩
    exact .inr ⟨_,List.mem_append_left _ m,e.trans (List.prefix_append _ _)⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt b)
  rw [add,Tree.cols,← List.drop_drop,List.drop_left]
  cases i with
  | zero => exact .inr ⟨d,by simp,by simp⟩
  | succ i =>
    unfold R5ZTreeBT.width at k;rw [add,Tree.cols,List.length_append,chunk,List.length_cons] at k
    have a : i < (rem (width F) d).cols.length := by unfold R5ZTreeBT.width at *;omega
    rw [chunk,List.drop_succ_cons,List.drop_eq_getElem_cons a]
    left;refine ⟨_,_,rfl,larger ?_⟩
    exact high_shift l u _ (List.getElem_mem _)

theorem col_lt (q i : ℕ) {a b : Column} (l : tokens a < tokens b) :
    tokens (Tree.mapCol (shiftVal q i) a) < tokens (Tree.mapCol (shiftVal q i) b) := by
  have t := (shift_lt_shift q i).mpr ((board_lt [a] [b]).mpr (List.Lex.rel l))
  rw [ker_shift_node,ker_shift_node,board_lt] at t
  exact (List.cons_lt_cons_iff.mp t).resolve_right (by simp)

theorem first_history (a : RealHead h) (g : Admission (anchor n) x h) : History x.val.val [] := by
  intro j l t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j from l)
  rw [R5ZTreeBT.width,initial a.1.1 g,rem,shift,ker_map_cols,Tree.cols,List.length_cons,
    List.length_cons,List.length_cons,List.length_map] at t
  have m : i < h.cols.tail.length := by omega
  rw [initial a.1.1 g,rem,ker_shift_node,Tree.cols,← List.drop_drop,List.drop_succ_cons,
    List.drop_succ_cons,List.drop_succ_cons,List.drop_zero,← List.map_drop,List.drop_eq_getElem_cons m,List.map_cons]
  have k := List.getElem_mem m
  exact .inl ⟨_,_,rfl,col_lt 1 1 (bigger (a.1.1.2 _ k) ((clean a).2 _ (List.mem_of_mem_tail k)))⟩

theorem chunk_move (h : 2 < q) (l : q ≤ j) (t : j ≤ r) (d : Forest) :
    (chunk j d).map (Tree.mapCol (shiftVal q (r-j))) = chunk r d := by
  have eq : Tree.mapCol (shiftVal q (r-j)) (pair 2) = pair 2 := by
    simp [pair,bare,lowRoot,treeMapCol_eq_map,Tree.empty,Tree.map,Tree.mapCols,shiftVal,show ¬ q ≤ 2 by omega,show ¬ q ≤ 0 by omega]
  rw [chunk,List.map_cons,eq,← ker_map_cols,rem,shift,treeMap_map,chunk,rem,shift]
  congr 3;funext i;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega

theorem History.barrier (a : History F es) (top : ∀ b ds, cs = b::ds → tokens b ≤ tokens (pair 2))
    (kids : ∀ e ∈ es, board cs ≤ board (chunk (width F) e)) : Barrier F cs := by
  refine ⟨top,?_⟩
  intro q j h l t
  rcases a j (by omega) t with ⟨b,ds,e,v⟩|⟨e,m,f⟩
  · rw [e,List.map_cons]
    cases cs with
    | nil => exact le_of_lt List.Lex.nil
    | cons c cs =>
      have k := col_lt q (width F-j) v
      have eq : Tree.mapCol (shiftVal q (width F-j)) (pair 2) = pair 2 := by
        simp [pair,bare,lowRoot,treeMapCol_eq_map,Tree.empty,Tree.map,Tree.mapCols,shiftVal,show ¬ q ≤ 2 by omega,show ¬ q ≤ 0 by omega]
      rw [eq] at k
      exact le_of_lt (List.Lex.rel ((top _ _ rfl).trans_lt k))
  have k := f.map (Tree.mapCol (shiftVal q (width F-j)))
  rw [chunk_move h l t.le] at k
  exact (kids e m).trans (le_of_not_gt (k.map tokens).le)

theorem chunk_le (u : DoubleBlock d) (v : DoubleBlock e) (t : d ≤ e) (r : ℕ) :
    board (chunk r d) ≤ board (chunk r e) := by
  rcases t.eq_or_lt with rfl|l
  · exact le_rfl
  apply le_of_lt;apply strict_cons
  rw [← board_lt,node_cols,node_cols,rem,rem,shift_lt_shift,board_lt];exact (tails_lt u v).mp l
end R5ZGraftBT
