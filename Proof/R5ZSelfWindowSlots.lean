import R5ZSelfWindowCut
/-! 基本列上再删去末单宿主，复制任意多个裸槽。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSelfWindow
open R5ZSelfRank (dst array)
open R5PointAnchor (child code)
open R5ZFullPairRank (row pair endSlot)
open R5TriProbe (R)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R4Validity (enc enc_node enc_empty col cell)
open R5Z.Phys (board tokens board_lt board_le tokens_inj)
open Ordinal
noncomputable section

def strip (n m : ℕ) : BTBMS.Forest :=
  .node ((array n).cols ++ [[pair n] ++ List.replicate m (n,.empty)])

theorem append (cs : List BTBMS.Column) (v : BTBMS.Column) :
    enc (.node (cs ++ [v])) = (enc (.node cs)).snoc (col v) := by
  apply Scope.cols_inj
  rw [enc_node,enc_node,Expr.columns,TBMSY.Band.list_columns,TBMSY.Band.list_columns,
    List.map_append,List.map_singleton]

theorem width (n : ℕ) : (enc (array n)).columns.length = n+1 := by
  rw [array,enc_node,TBMSY.Band.list_columns,List.length_map,List.length_cons,List.length_map,List.length_range]

theorem cutCode (n : ℕ) : code (line n) = (enc (array n)).snoc
    ((col [pair n]).snoc (n+1) (Expr.nil.snoc (Column.nil.snoc (n+2) .nil))) := by
  rw [code,segment,append]
  simp [row,endSlot,col,cell,enc_node,enc_empty,Expr.ofColumns,Column.ofEntries]
  rw [array,enc_node];rfl

theorem active (n : ℕ) : R5PointAnchor.Live (code (line n)) := by
  rw [cutCode];exact ⟨_,_,_,_,rfl⟩

theorem slots (n m : ℕ) : (child (line n) m).val.val = strip n m := by
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [cutCode,strip,append]
  have a : col ([pair n] ++ List.replicate m (n,.empty)) =
      TBMS.Floor.refine (col [pair n]) (n+1) (List.replicate m .nil) := by
    apply column_eq
    rw [R4Validity.entries,TBMS.Floor.refine_entries,R4Validity.entries,List.map_append,
      List.map_replicate,List.map_replicate]
    simp only [cell,enc_empty]
  have ne : col [pair n] ≠ .nil := by simp [col,Column.ofEntries]
  rw [a,Raw.fs,run]
  simp [locate,ne,dropLast,Expr.columns,width]
  rfl

theorem sandwich (n m : ℕ) : R (line n) < R (child (line (n+1)) m) ∧
    R (child (line (n+1)) m) < R (line (n+1)) := by
  refine ⟨?_,R5PointAnchor.smaller (active _).ne _⟩
  rw [R5TriProbe.compare,slots,written,strip]
  let cs := (array (n+1)).cols
  change BTBMS.Tree.node cs < (BTBMS.Tree.node (cs ++ [_]) : BTBMS.Forest)
  rw [board_lt,board,board,List.map_append,List.map_singleton]
  conv => lhs;rw [←List.append_nil (cs.map tokens)]
  exact List.Lex.append_left _ .nil _

theorem sampled (f : ℕ → ℕ) : (⨆ n, R (child (line (n+1)) (f n))) = R dst := by
  refine le_antisymm (Ordinal.iSup_le fun n => ((sandwich n _).2.trans (below _)).le) ?_
  rw [←cofinal]
  exact Ordinal.iSup_le fun n => (sandwich n (f n)).1.le.trans
    (Ordinal.le_iSup (fun i => R (child (line (i+1)) (f i))) n)
end
end R5ZSelfWindow
