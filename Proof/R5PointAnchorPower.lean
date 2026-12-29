import R5PointAnchorCopies
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview TBMS.Native TBMSY.BTBMS.NER Ordinal
open R5TriProbe (R)
open scoped Ordinal
noncomputable section
variable {a x y : Cut} {u : Move} {cs : List Column}

theorem first_nil (h : (code a).columns = .nil :: cs) : code a ≠ .nil := by
  intro e; simp [e,Expr.columns] at h

theorem rank_power (head : (code a).columns = .nil :: cs)
    (l : (code a).columns.length = u.d) (z : u.z = bare 1)
    (e : code y = join (code a) u (code x)) : R y = R a * ω ^ R x := by
  have pos : 0 < R a := lt_of_le_of_lt bot_le (smaller (first_nil head) 0)
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing y with
  | h x ih =>
    rcases split_word (code x) with nil|⟨b,last⟩|live
    · rw [nil] at e
      rw [code_inj (show code y = code a from e),rank_nil nil,opow_zero,mul_one]
    · have near : code y = (join (code a) u b).snoc (bare 1) := by
        rw [e,last,join,Move.word,Move.column,z]; rfl
      have e0 : code (child y 0) = join (code a) u b := by
        apply next_code
        rw [near]
        have h : (join (code a) u b).columns = .nil :: (cs ++ (u.word b).columns) := by
          rw [join,Expr.columns_append,head,List.cons_append]
        rw [bare,cut_root h,blocks,List.append_nil]
        exact congrArg some (Raw.Scope.cols_inj (TBMSY.Band.list_columns _))
      have f : code (child y 0) = join (code a) u (code (child x 0)) := by rw [drop _ last,e0]
      have m : (code (child y 0)).columns = .nil :: (cs ++ (u.word b).columns) := by
        rw [e0,join,Expr.columns_append,head,List.cons_append]
      rw [← e0] at near
      rw [single_rank near m,rank_last last,ih _ (prior (by simp [last]) 0) f,opow_succ,mul_assoc]
    · have step (n : ℕ) := ih _ (prior live.ne n) (move_step live l e n)
      rw [rank_limit (move_live live e),rank_limit live,
        (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
        (isNormal_mul_right pos).map_iSup bddAbove_of_small]
      exact congrArg iSup (funext step)
end
end R5PointAnchor
