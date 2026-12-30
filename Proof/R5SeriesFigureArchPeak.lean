import R5SeriesFigureArchNear

/-! 落点之后仍有双头时，实际地址可取原像后接 4、6。此点自身提供单出口复制。 -/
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

def peak (s : Data) : Data := (s.1 ++ [4,6],.node (s.2.cols ++
  [[(0,.empty),(0,.empty)],[(s.2.cols.length,.empty),(0,.empty)]]))

theorem peak_cols (s : Data) : cols (peak s) = cols (four s) ++ [dbl (width s) 0] := by
  rw [Fall.four_cols,cols,cols,peak,R4Validity.columns,R4Validity.columns,BTBMS.Tree.cols,List.map_append,
    List.append_assoc,Nest.Floor.wide]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

noncomputable section

structure Peak (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut)
    (w : GeneratedExpr) (t : Cut) : Prop where
  step : Step K v z y x
  pre : ∃ P, Trace (board v) (code z).columns P ∧ P 2 0
  over : Fall.Over K (board w) (board y)
  mark : Stamp (board w) (board y).n (board v).n 2
  col : (code t).columns = (code x).columns ++ [dbl (code z).columns.length 0]

def High (K : ℕ) (s : Data) := ∃ v z y x w t, s = raw v z ∧ Peak K v z y x w t

namespace Peak
variable (f : Peak K v z y x w t)
include f

theorem wide : 5 ≤ (board v).n := by
  have b0 := congrArg Table.n f.step.base.front;rw [take_n,begin_n (by omega)] at b0;omega

theorem trace : ∃ P, Trace (board y) (code x).columns P ∧ P (board v).n (code z).columns.length := by
  obtain ⟨_,g,h0⟩ := f.pre
  rw [f.step.col,TBMS.Native.Expr.columns]
  exact ⟨_,Trace.mark f.step.over.size (f.step.over.slice.cross (by decide : 0 < 1))
    (by rw [f.step.over.front];exact g) f.step.mark h0 h0,.inr ⟨rfl,rfl⟩⟩

theorem level : Level K (board w) t := by
  have i := f.wide
  have w0 := f.step.over.size
  obtain ⟨_,g,h0⟩ := f.trace
  have m := Trace.mark f.over.size (f.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board w).take (board y).n) _ _ by rw [f.over.front];exact g) f.mark h0 (Wave.root_zero g)
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ (board y).n),f.over.front,f.step.level.front],
    m.chain,f.over.slice.attached,Grid.solve _ m f.col⟩

theorem eq : peak (raw v z) = raw w t := by
  have k : w.val.val.take (board y).n = y.val.val := by
    change (OmegaY.Expansion.Dynamics.take w.val (board y).n).val = _
    apply congrArg Subtype.val;apply code_injective;rw [code_take];exact f.over.front
  have n : w.val.val.length = (board y).n+1 := (code_n _).symm.trans f.over.size
  have h : Digit.Base w.val := fun {_ _} b => (f.over.slice.cross (by decide : 0 < 1) (Table.lt b) le_rfl b).1
  have m := All.initial (s:=w.val) n f.mark h
  have e : y.val.val = v.val.val ++ [4] := (congrArg Prod.fst f.step.eq).symm
  rw [← Affine.num_take _ (Table.lt f.mark.low),k,e,show (board v).n=v.val.val.length from code_n _,show Affine.num (v.val.val ++ [4]) v.val.val.length = 4 by rw [Affine.num,List.getElem?_concat_length];rfl] at m
  have r := All.take_digit (by omega : (board y).n < w.val.val.length)
  rw [← n,List.take_length,m,k,e,List.append_assoc] at r
  refine Prod.ext r.symm (All.cols_inj (p:=peak (raw v z)) (q:=raw w t) ?_)
  rw [peak_cols,f.step.eq];exact f.col.symm

end Peak
end
end R5Series.Figure.Gate.Arch
