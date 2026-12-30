import R5SeriesFigureFallFour

/-! 普通侧在首次跌落处接入任意较低指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level Matched)
open Ordinal
open scoped Ordinal
variable {K j r a m n : ℕ} {y v u b : GeneratedExpr} {x z t d : Cut} {p q s : Data}

def powerB (x z : BTBMS.Forest) := placeB x.cols.length 0 x z

theorem powerB_eq (p q : Data) : powerB p.2 q.2 = placeB (width p) 0 p.2 q.2 := by
  rw [powerB,Nest.Floor.wide]

theorem code_power (z t : Cut) : R4Validity.enc (powerB z.val.val t.val.val) =
    Socket.out (code z).columns 0 (code t) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  have l : (code z).columns.length = z.val.val.cols.length := Nest.Floor.wide ([],z.val.val)
  rw [Socket.out_cols,Socket.run,l,moved,powerB,placeB,List.take_length,R4Validity.columns,
    BTBMS.Tree.cols,List.map_append,← R4Validity.columns,R4Validity.columns (BTBMS.Scan.shift 0 _ t.val.val),
    List.map_map,List.map_map]
  exact congrArg ((code z).columns ++ ·) (List.map_congr_left (fun c _ => filled c 0))

noncomputable section

theorem Step.child_code (k : Step K v z y x) (n : ℕ) :
    code (child x (n+1)) = Socket.out (code z).columns 0 (code (child x n)) := by
  have r := k.base.fixed.ready
  obtain ⟨_,_,h,u⟩ := r
  have q : Ready (code (child x n)).columns := by
    rw [R5PointAnchor.double_cols k.col h]
    exact k.base.fixed.ready.more (R5PointAnchor.clear_blocks u (R5PointAnchor.clear_bare (by decide)) _ _ _)
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [R5PointAnchor.double_cols k.col h,R5PointAnchor.recursion h,← R5PointAnchor.double_cols k.col h,
    Socket.out_cols,Socket.run,Socket.full q]

theorem ordinary_rank (m : Ready (code z).columns) (f : code d = Socket.out (code z).columns 0 (code t)) :
    R d = R z * ω ^ R t := by
  obtain ⟨h,_,e,_⟩ := m
  apply R5PointAnchor.rank_power (u:=R5PointAnchor.hook _ h) e rfl rfl
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [f,Socket.out_cols,Socket.run,Socket.real_ports h,R5PointAnchor.join,TBMS.Native.Expr.columns_append,
    R5PointAnchor.Move.cols];rfl

theorem Step.ordinary (k : Step K v z y x) (l : R t < R x) :
    ∃ d : Cut, powerB z.val.val t.val.val = d.val.val ∧ R d = R z * ω ^ R t ∧ R d < R x := by
  obtain ⟨n,f⟩ := R5PointAnchor.cofinal l
  obtain ⟨d,h,c⟩ := Rows.shrink (Nat.zero_lt_one.trans k.base.fixed.ready.1) (k.child_code n) f
  exact ⟨_,R4Validity.enc_injective ((code_power z t).trans c.symm),ordinary_rank k.base.fixed.ready c,
    h.trans_lt (R5PointAnchor.smaller (by rw [k.col];simp) _)⟩

theorem power_cols (p q : Data) :
    (powerB p.2 q.2).cols.length = p.2.cols.length + q.2.cols.length := by
  obtain ⟨_,⟨_⟩⟩ := q
  rw [powerB,placeB,BTBMS.Tree.cols,List.take_length,List.length_append,List.length_map,
    BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Scan.treeMapCols_eq_map,List.length_map];rfl

open BTBMS BTBMS.Scan in
theorem unpower (x z : Forest) (h : 0 < x.cols.length) : pullB x.cols.length 0 (powerB x z) = z := by
  let j := x.cols.length
  have g : Tree.node (((shift 0 j z).cols.map (fill 0)).map (stripPort 0)) = shift 0 j z := by
    obtain ⟨cs⟩ := z
    rw [shift,Tree.map,Tree.cols,treeMapCols_eq_map,List.map_map,List.map_map]
    apply congrArg Tree.node
    apply List.map_congr_left;exact fun c _ => strip_fill h c
  have f : (fun a => a-j) ∘ BTBMS.shiftVal 0 j = id := by funext a;simp [BTBMS.shiftVal]
  rw [pullB,powerB,placeB,Tree.cols,List.take_length,List.drop_left,g,shift,treeMap_map,f,treeMap_id]

end
end R5Series.Figure.Gate.Fall
