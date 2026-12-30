import R5SeriesFigureWaveClip

/-! 由紧邻单头在同一低尾里构造 ε 迭代上确界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Wave
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (Trace Stamp dbl)
open Layer (Points)
open Nest (Level Matched)
open Fall (Single Mark Over Step four)
open Affine (num)
variable {K j r a i u n : ℕ} {y v w : GeneratedExpr} {x z t : Cut} {p q s : Data}
  {A B : Table} {P : Points} {cs : List TBMS.Native.Column}

def peak (s : Data) : Data := (s.1 ++ [4,5],.node (s.2.cols ++ [[(0,.empty),(0,.empty)],[(s.2.cols.length,.empty)]]))

def row (s : Data) (n : ℕ) : Data := (s.1 ++ List.replicate n 4,
  .node (s.2.cols ++ List.replicate n [(0,.empty),(0,.empty)]))

theorem row_zero (s : Data) : row s 0 = s := by
  obtain ⟨_,⟨_⟩⟩ := s;simp [row,BTBMS.Tree.cols]

theorem row_succ (s : Data) (n : ℕ) : row s (n+1) = four (row s n) := by
  simp only [row,four,List.replicate_succ',List.append_assoc,BTBMS.Tree.cols]

theorem row_one (s : Data) : row s 1 = four s := by rw [row_succ,row_zero]

theorem row_cols (s : Data) (n : ℕ) : cols (row s n) = cols s ++ List.replicate n (dbl 0 0) := by
  induction n with
  | zero => rw [row_zero,List.replicate_zero,List.append_nil]
  | succ n ih => rw [row_succ,Fall.four_cols,ih,List.replicate_succ',List.append_assoc]

theorem one_col (s : Data) : cols (peak s) = cols (four s) ++ [R5PointAnchor.bare (width s+1)] := by
  rw [Fall.four_cols,peak,cols,R4Validity.columns,BTBMS.Tree.cols,List.map_append,← R4Validity.columns,Nest.Floor.wide]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty,List.append_assoc];rfl

noncomputable section

structure End (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut)
    (w : GeneratedExpr) (t : Cut) : Prop extends Pair K v z y x where
  overLast : Over K (board w) (board y)
  lastPeak : (board w).Peak (board y).n G (board v).n
  lastCol : (code t).columns = (code x).columns ++ [R5PointAnchor.bare ((code z).columns.length+1)]

theorem end_of_pair (b : Pair K v z y x) : ∃ w t, End K v z y x w t := by
  obtain ⟨A,t,c,g,m⟩ := b.adjacent
  obtain ⟨w,rfl⟩ := c.slice.real
  exact ⟨_,_,b,c,g,m⟩

namespace End

theorem left (b : End K v z y x w t) : y.val.val = v.val.val ++ [4] := (congrArg Prod.fst b.eq).symm

theorem length (b : End K v z y x w t) : (board y).n = (board v).n+1 := b.over.size

theorem long (b : End K v z y x w t) : 5 ≤ (board v).n := by
  have h := congrArg Table.n b.base.front;rw [take_n,begin_n (by omega)] at h;omega

theorem value (b : End K v z y x w t) : peak (raw v z) = raw w t := by
  have f : w.val.val.take (board y).n = y.val.val := by
    have l : OmegaY.Expansion.Dynamics.take w.val (board y).n = y.val := by
      apply code_injective;rw [code_take];exact b.overLast.front
    exact congrArg Subtype.val l
  have e : w.val.val.length = (board y).n+1 := (code_n _).symm.trans b.overLast.size
  have d : (board v).n = v.val.val.length := code_n _
  have k := b.long
  have h := Affine.base (s:=w.val) e (by omega : 0 < (board v).n) b.lastPeak
  rw [← Affine.num_take _ b.lastPeak.left,f,b.left,d,num,num,List.getElem?_concat_length] at h
  have u := All.take_digit (by omega : (board y).n < w.val.val.length)
  rw [← e,List.take_length,f,num,h,b.left,List.append_assoc] at u
  refine Prod.ext u.symm (All.cols_inj (p:=peak (raw v z)) (q:=raw w t) ?_)
  rw [one_col,b.eq];exact b.lastCol.symm

theorem trace_x (b : End K v z y x w t) : ∃ P,
    Trace (board y) (code x).columns P ∧ P (board v).n (code z).columns.length := by
  obtain ⟨P,e,h⟩ := b.trace
  have f := Trace.mark b.length (b.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code z).columns P by rw [b.over.front];exact e) b.mark h h
  rw [b.col,TBMS.Native.Expr.columns]
  exact ⟨_,f,.inr ⟨rfl,rfl⟩⟩

theorem level_last (b : End K v z y x w t) : Level K (board w) t := by
  obtain ⟨P,d,h⟩ := b.trace_x
  have o := b.long
  have k := b.overLast.size
  have m := b.length
  have e : Layer.After (board w) (board y).n (board v).n := by
    refine ⟨by omega,b.lastPeak.left,fun {j} l n => ?_,?_⟩
    · obtain rfl : j = (board y).n := by omega
      exact b.lastPeak.bit
    intro g i j _ l h1
    have := bound h1
    obtain rfl : j = (board y).n := by omega
    have q := ((b.lastPeak.high h1).1).antisymm (minG h1)
    exact ⟨q,(b.lastPeak.high h1).2 q⟩
  obtain ⟨c,a,u,_⟩ := Nest.Floor.one_exists K
  have l : wt (board y).n (board w) = R c := by
    rw [wt_blank k le_rfl (fun l h => l.not_gt (Table.lt h)),wt_empty (by rw [take_n];omega),
      Order.succ_eq_add_one,zero_add,u]
  have g := Trace.part (A:=board w) (by omega : (board y).n ≤ (board w).n)
    (by rw [b.overLast.front];exact d) e h l
  refine ⟨by rw [← take_take _ (by omega : 5 ≤ (board y).n),b.overLast.front,b.level.front],g.chain,
    b.overLast.slice.attached,Grid.solve _ g ?_⟩
  rw [b.lastCol,a,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.nil_append,
    List.map_cons,List.map_nil,Socket.port_nil]

end End

theorem bound_pair (b : Mark K j r p s) : ∃ v z y x w t, s = raw v z ∧ End K v z y x w t := by
  obtain ⟨v,z,rfl,_⟩ := b.limit
  obtain ⟨_,_,k⟩ := make b
  obtain ⟨_,_,f⟩ := end_of_pair k;exact ⟨_,_,_,_,_,_,rfl,f⟩

theorem matched (b : Mark K j r p s) : Matched K (peak s) := by
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := bound_pair b;exact ⟨_,_,h.value,h.level_last⟩

end
end R5Series.Figure.Gate.Wave
