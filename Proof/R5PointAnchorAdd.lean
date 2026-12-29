import R5PointAnchorRank
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview R4Validity TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
noncomputable section
variable {a x y : Cut} {u : Move}

noncomputable def join (a : Expr) (u : Move) (x : Expr) := a.append (u.word x)

theorem move_step (h : Live (code x)) (l : (code a).columns.length = u.d)
    (e : code y = join (code a) u (code x)) (n : ℕ) :
    code (child y n) = join (code a) u (code (child x n)) := by
  apply next_code
  rw [e]
  exact u.transport (spine_std x.val.property (live_std h).1 (live_std h).2) h.ne l (fs x n)

theorem move_live (h : Live (code x)) (e : code y = join (code a) u (code x)) : Live (code y) := by
  obtain ⟨b,c,v,t,h⟩ := h
  rw [e,h,join,Move.word,Move.column,Expr.append_snoc]
  exact ⟨_,_,_,_,rfl⟩

noncomputable def free (d : ℕ) : Move := ⟨d,.nil,.inl rfl⟩
noncomputable def plus (a x : Expr) := join a (free a.columns.length) x

theorem split_word (x : Expr) : x = .nil ∨ (∃ b, x = Expr.snoc b .nil) ∨ Live x := by
  cases x with
  | nil => exact .inl rfl
  | snoc b c =>
    cases c with
    | nil => exact .inr (.inl ⟨_,rfl⟩)
    | snoc => exact .inr (.inr ⟨_,_,_,_,rfl⟩)

theorem prior (ne : code x ≠ .nil) (n : ℕ) : below (child x n) x :=
  (R5TriProbe.compare _ _).mp (smaller ne n)

theorem drop (b : Expr) (h : code x = b.snoc .nil) (n : ℕ) : code (child x n) = b := by
  apply next_code; rw [h]; rfl

theorem rank_add (e : code y = plus (code a) (code x)) : R y = R a + R x := by
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing y with
  | h x ih =>
    rcases split_word (code x) with nil|⟨b,last⟩|live
    · rw [nil] at e
      rw [code_inj (show code y = code a from e),rank_nil nil,add_zero]
    · have near : code y = (plus (code a) b).snoc .nil := by rw [e,last]; rfl
      have z : code (child y 0) = plus (code a) (code (child x 0)) := by
        rw [drop _ last,drop _ near]
      rw [rank_last near,rank_last last,ih _ (prior (by simp [last]) 0) z,Order.succ_eq_add_one, Order.succ_eq_add_one,add_assoc]
    · have step (n : ℕ) := ih _ (prior live.ne n) (move_step live rfl e n)
      rw [rank_limit (move_live live e),rank_limit live,(isNormal_add_right _).map_iSup bddAbove_of_small]
      exact congrArg iSup (funext step)

open BTBMS.Scan in
theorem free_enc (d : ℕ) (e : BTBMS.Forest) :
    (free d).word (enc e) = raise 1 d (enc e) := by
  cases e with | node cs =>
  apply Scope.cols_inj
  rw [Move.cols,raised_columns,columns,BTBMS.Tree.cols,List.map_map,List.map_map]
  refine List.map_congr_left fun c hc => ?_
  change (free d).column (col c) = raiseColumn 1 d (col c)
  have t : (free d).column (col c) = (free d).cells (col c) := by cases col c <;> rfl
  apply column_eq
  rw [t,Move.ents,raised_entries,entries,List.map_map,List.map_map]
  refine List.map_congr_left fun ⟨p,h⟩ m => ?_
  simp [cell,Move.cell,raised,free_enc d h,bump,show (free d).d = d by rfl]
termination_by sizeOf e
decreasing_by
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem m
  simp at b ⊢; omega
end
end R5PointAnchor
