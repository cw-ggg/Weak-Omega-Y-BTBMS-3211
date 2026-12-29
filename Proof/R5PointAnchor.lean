import R5PointAnchorPower
/-! 高种子 L、双裸列 J 与嵌套点 T 的实际普通域地址。 -/
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview R4Validity TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5TriProbe (R)
open R5TriAnchor (jump peak ladder paths)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section

abbrev L := R5TriProbe.node 1

noncomputable def J : Cut := ⟨⟨jump,(paths 0).2.1⟩,
  lt_trans (show jump < R5TriProbe.A 2 1 by decide +kernel)
    (show R5TriProbe.A 2 1 < point.val by rw [R5TriProbe.at_zero]; exact R5WEqualityWindow.earlier 1)⟩

noncomputable def T : Cut := ⟨⟨peak,(paths 0).2.2.1⟩,
  lt_trans (show peak < R5TriProbe.A 2 1 by decide +kernel)
    (show R5TriProbe.A 2 1 < point.val by rw [R5TriProbe.at_zero]; exact R5WEqualityWindow.earlier 1)⟩

noncomputable def row (n : ℕ) := child T n
abbrev D := row 2
noncomputable def mixed := child (row 1) 1
noncomputable def term (n : ℕ) := child J n

theorem row_val (n : ℕ) : (row n).val.val = ladder n :=
  Option.some.inj ((expand T n).symm.trans (R5TriAnchor.peak_step n))

noncomputable def attach : Move := ⟨2,bare 1,.inr ⟨1,by decide,rfl⟩⟩

noncomputable def high : Column := .snoc .nil 1 (.snoc (.snoc .nil ((bare 2).snoc 2 .nil)) (bare 2))

theorem code_L : code L = one.snoc high := by
  change enc (R5TriProbe.L 1) = _
  rw [R5TriProbe.code_L]; rfl

theorem code_J : code J = (code L).snoc ((bare 1).snoc 1 .nil) := by
  rw [code_L]
  change enc jump = _
  simp only [jump,R5TriAnchor.r,R5TriAnchor.l,R5TriAnchor.bare,enc_node,enc_empty,
    col,cell,List.map_cons,List.map_nil]
  rfl

theorem mixed_code : code mixed = (code J).snoc ((bare 3).snoc 1 .nil) := by
  apply next_code
  rw [code,row_val,code_J,code_L]
  simp only [ladder,R5TriAnchor.r,R5TriAnchor.l,R5TriAnchor.bare,enc_node,enc_empty,
    col,cell,List.map_cons,List.map_nil,List.map_replicate]
  decide +kernel

theorem term_cols (n : ℕ) : (code (term n)).columns =
    [.nil,high] ++ blocks [high] (bare 1) 2 0 n := by
  have e : (code L).columns = [.nil,high] := by rw [code_L]; rfl
  have s := cut_root e (bare 1) n
  rw [← code_J,e] at s
  rw [term,next_code s,TBMSY.Band.list_columns]; rfl

theorem term_zero : term 0 = L := by
  apply code_inj; apply Scope.cols_inj; rw [term_cols,code_L]; rfl

theorem shift_high (j : ℕ) :
    attach.column (raiseColumn 1 j high) = raiseColumn 1 2 (raiseColumn 1 j high) := by
  simp [attach,high,Move.column,Move.cells,Move.word,raise,raiseColumn,bare,bump]

theorem shift_tail (j n : ℕ) :
    (blocks [high] (bare 1) 2 j n).map attach.column =
      (blocks [high] (bare 1) 2 j n).map (raiseColumn 1 2) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [blocks]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,shift_high,ih]
    simp [attach,Move.column,Move.cells,Move.word,raise,raiseColumn,bare,bump]

theorem term_succ (n : ℕ) : code (term (n+1)) = join (code L) attach (code (term n)) := by
  apply Scope.cols_inj
  rw [term_cols,join,Expr.columns_append,Move.cols,term_cols,code_L]
  have t := recursion (x := one.snoc high) (cs := [high]) rfl (bare 1) n
  rw [show (one.snoc high).columns = [.nil,high] from rfl] at t
  rw [show ([Column.nil,high]).length = 2 by rfl] at t
  rw [t]
  have hi : attach.column high = raiseColumn 1 2 high := by simpa only [fixedCol] using shift_high 0
  simp only [List.cons_append,List.nil_append,List.tail_cons,List.map_cons,hi,shift_tail]
  rfl

theorem term_rank (n : ℕ) : R (term (n+1)) = R L * ω ^ R (term n) := by
  apply rank_power (cs := [high]) _ _ rfl (term_succ n) <;> rw [code_L] <;> rfl

theorem jump_rank (fix : ω ^ R L = R L) : R J = epsilonAbove (R L) := by
  rw [rank_limit (x := J) ⟨_,_,_,_,code_J⟩]
  exact R5TriAnchor.jump_limit fix (fun n => R (term n)) (by rw [term_zero]) term_rank
end
end R5PointAnchor
