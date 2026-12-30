import R5SeriesFigureArchRepeat

/-! 普通复制保持闭段内部码，按实际首列宽度重置出口。 -/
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
open TBMSY.BTBMS.NER (bump)
namespace Source
variable (f : Source K u b a i v z y x)
include f

theorem greater (n : ℕ) : i < (code (child x n)).columns.length := by
  induction n with
  | zero => rw [f.rep.1];exact f.wide
  | succ n _ =>
    have h := f.wide
    rw [f.rep.2,Grid.splice,List.length_append,List.length_append];omega

theorem length (n : ℕ) : (code (child x (n+1))).columns.length =
    (code (child x n)).columns.length + ((code z).columns.length-i) := by
  have h := f.wide
  rw [f.rep.2,Grid.len_splice (f.greater n) (by rw [List.length_append,List.length_singleton];omega)]

theorem copied (n : ℕ) : (code (child x (n+1))).columns =
    Socket.run ((code (child x n)).columns ++ [dbl 0 0]) (code (child x n)).columns.length (code b) := by
  let cs := (code z).columns
  let d := cs.length-i
  have si : i < cs.length := f.wide
  have li : (cs ++ [dbl 0 0]).length = i+d+1 := by rw [List.length_append,List.length_singleton];unfold d;omega
  induction n with
  | zero =>
    have st : (cs.take i).length = i := by rw [List.length_take,min_eq_left si.le]
    have m := Grid.splice_out (b:=cs ++ [dbl 0 0]) (u:=i) (cs:=cs.take i ++ [dbl 0 0])
      (by rw [List.length_append,st,List.length_singleton];omega) li i (code b)
    have g : Grid.splice (cs ++ [dbl 0 0]) (cs.take i ++ [dbl 0 0]) i d = (cs ++ [dbl 0 0]) := by
      rw [Grid.splice,List.drop_eq_nil_of_le (by rw [List.length_append,st];exact le_rfl),List.map_nil,List.append_nil]
    rw [g,TBMSY.BTBMS.NER.bump,if_neg (lt_irrefl _),show i+d=cs.length by unfold d;omega] at m
    rw [f.rep.2,f.rep.1];change Grid.splice _ cs _ _ = _
    have eq : Socket.run (cs.take i ++ [dbl 0 0]) i (code b) = cs := f.out.symm
    rw [eq] at m;exact m
  | succ n ih =>
    have k := f.greater n
    have m := Grid.splice_out (cs:=(code (child x n)).columns ++ [dbl 0 0]) (u:=i)
      (by rw [List.length_append];omega) li (code (child x n)).columns.length (code b)
    have p := f.pos
    rw [Grid.splice_dbl k,TBMSY.BTBMS.NER.bump,if_pos p,TBMSY.BTBMS.NER.bump,if_neg k.not_gt,
      ← ih] at m
    rw [f.rep.2 (n+1),f.length n]
    have h : Grid.splice (cs ++ [dbl 0 0]) (code (child x n)).columns i d =
        (code (child x (n+1))).columns := (f.rep.2 n).symm
    rw [h] at m;exact m

end Source
end
end R5Series.Figure.Gate.Arch
