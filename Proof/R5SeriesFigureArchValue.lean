import R5SeriesFigureArch

/-! 按原始弱词和森林列恢复真实的整秩配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section

namespace Link
variable (f : Link K v z y x u b w t)
include f

theorem rank : wt (board y).n (board w) = R b := by
  obtain ⟨_,g⟩ := f.bridge
  exact g.rank.symm.trans (Zero.slice f.cap).2.1

theorem size : (board u).n + (board y).n = (board w).n + 2 := by
  obtain ⟨_,g⟩ := f.bridge;exact g.len

theorem after : Layer.After (board w) (board y).n (board v).n := by
  obtain ⟨_,g⟩ := f.bridge;exact g.exit

theorem head : w.val.val.take (board y).n = y.val.val := by
  change (OmegaY.Expansion.Dynamics.take w.val (board y).n).val = _
  apply congrArg Subtype.val;apply code_injective;rw [code_take];exact f.front

theorem root : Affine.num w.val.val (board v).n = 4 := by
  have k : y.val.val = v.val.val ++ [4] := (congrArg Prod.fst f.step.eq).symm
  rw [← Affine.num_take _ f.after.early,f.head,k,board,code_n,len,Affine.num,List.getElem?_concat_length];rfl

theorem word : w.val.val.drop (board y).n = (u.val.val.drop 2).map (· + 3) := by
  obtain ⟨_,g⟩ := f.bridge
  have m := f.size
  have a : (board u).n = u.val.val.length := code_n _
  have q0 : (board w).n = w.val.val.length := code_n _
  rw [a,q0] at m
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];omega)
  intro i r l
  rw [List.length_drop] at r
  have q := Move.value (s:=u.val) (t:=w.val) g.attached g.exit g.forward g.back g.len
    (by omega : 2 ≤ 2+i) (by unfold len;omega)
  rw [mv_add le_rfl,at_mv,f.root,Affine.num,Affine.num,List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega),Option.getD_some,Option.getD_some] at q
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop];omega

theorem eq : roof (raw v z) (raw u b) = raw w t := by
  have e : width (raw v z) = (code z).columns.length := rfl
  have h : (code x).columns.length = (code z).columns.length+1 := by
    rw [f.step.col,TBMS.Native.Expr.columns,List.length_append];rfl
  refine Prod.ext ?_ (R4Validity.enc_injective ?_)
  · rw [roof,f.step.eq];change y.val.val ++ (u.val.val.drop 2).map _ = w.val.val
    rw [← f.head,← f.word,List.take_append_drop]
  rw [roof,f.step.eq,e,← h]
  change R4Validity.enc (placeB _ _ x.val.val b.val.val) = code t
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [f.out,Socket.out_cols,Socket.run,Gate.moved,placeB,R4Validity.columns,BTBMS.Tree.cols,
    List.map_append,List.map_take,← R4Validity.columns,R4Validity.columns (BTBMS.Scan.shift 0 _ b.val.val),
    List.map_map,List.map_map]
  change (code x).columns.take _ ++ _ = _
  rw [List.take_length]
  exact congrArg ((code x).columns ++ ·) (List.map_congr_left (fun c _ => filled c _))

end Link
end
end R5Series.Figure.Gate.Arch
