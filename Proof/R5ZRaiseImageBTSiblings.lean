import R5ZRaiseImageBTBranch
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZBTAdmit (spot ren off Present spot_col spot_resolve spot_mem spot_eq first_col first_spot)
open R5ZTreeBT (rem width)
open R5ZRenameBTFull (next_cols past_cols past_slot drop_col)
open R5WReselectReview (Cut)
variable {A d D : Forest} {x : Cut} {b u0 : ColAddr} {C : Column}
variable {ls : List Forest} {l : Layer} {e : Forest}

theorem siblings_exit (ex : Exit p cs) (u : R5ZTreeBT.Base l.val) (r : ℕ) :
    Exit (p+1) (putLayer r p l ++ cs) := by
  have z := R5ZTreeBT.put_exit u r p
  generalize putLayer r p l = ys at *
  cases ys with
  | nil => exact fun _ g => (ex _ g).trans (Nat.lt_succ_self _)
  | cons => exact z

theorem branch_move (lt : p < q) (le : q ≤ r) (n : ℕ) (d : Forest) :
    (branch r p d).map (Tree.mapCol (shiftVal q n)) = branch (r+n) p d := by
  have eq : Tree.mapCol (shiftVal q n) (pair p) = pair p := by
    simp [pair,bare,lowRoot,treeMapCol_eq_map,Tree.empty,Tree.map,Tree.mapCols,shiftVal,lt.not_ge,show ¬ q ≤ 0 by omega]
  rw [branch,List.map_cons,eq,← ker_map_cols,rem,shift,treeMap_map,branch,rem,shift]
  congr 3;funext i;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega

theorem siblings (lt : p < q) (le : q ≤ r) (ex : Exit p cs) (u : R5ZGraftBT.Prepared ⟨d::ls,Y⟩) :
    let ds := putLayer (r + d.cols.length) p ⟨ls,Y⟩ ++ cs
    board ds < board ((branch r p d ++ ds).map (Tree.mapCol (shiftVal q d.cols.length))) := by
  induction ls generalizing r d with
  | nil =>
    dsimp only;rw [List.map_append,branch_move lt le,put_nil]
    rcases R5ZGraftBT.base u.2.1 with z|⟨xs,z⟩
    · change Y = _ at z;subst Y
      cases cs with
      | nil => exact List.Lex.nil
      | cons C cs =>
        cases C with
        | nil => exact List.Lex.rel List.Lex.nil
        | cons x xs => exact List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (ex x.1 rfl))))
    rw [z,paintAll,List.map_cons,paint_nil];exact List.Lex.rel (List.Lex.cons List.Lex.nil)
  | cons e ls ih =>
    have v : R5ZGraftBT.Prepared ⟨e::ls,Y⟩ := ⟨(List.pairwise_cons.mp u.1).2,u.2.1,
      fun _ m => u.2.2 _ (.tail _ m)⟩
    dsimp only;rw [List.map_append,branch_move lt le,put_cons,List.append_assoc]
    rcases ((List.pairwise_cons.mp u.1).1 e (.head _)).eq_or_lt with g|g
    · change e = d at g;subst e
      rw [board,board,List.map_append];conv_rhs => rw [List.map_append]
      exact List.Lex.append_left _ (ih (le.trans (Nat.le_add_right _ d.cols.length)) v) (board (branch (r+d.cols.length) p d))
    have w := (u.2.2 _ (.head _)).1
    have z := (v.2.2 _ (.head _)).1
    apply List.Lex.cons
    apply R5ZTreeBT.stable_lt
    · rw [← board_lt,R5ZPaste.node_cols,R5ZPaste.node_cols,rem,shift_lt_shift,board_lt];exact (R5ZTreeBT.tails_lt z w).mp g
    intro C m D ys eq
    have j := siblings_exit (l:=⟨ls,Y⟩) ex (R5ZGraftBT.base u.2.1) (r+d.cols.length+e.cols.length)
    rw [eq] at j
    have h := R5ZTreeBT.high_shift (lt.trans_le (le.trans (Nat.le_add_right _ _))) w C m
    cases C with
    | nil => contradiction
    | cons x xs =>
      cases D with
      | nil => exact List.Lex.nil
      | cons y ys => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl ((j y.1 rfl).trans_le (of_decide_eq_true h))))
end R5ZRaiseImageBT
