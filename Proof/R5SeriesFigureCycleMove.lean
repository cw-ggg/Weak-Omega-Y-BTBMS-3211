import R5SeriesFigureCycleRoot

/-! 取落点单头的一次展开。首列重获双零父号，其余列可以整体搬移。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Exponents (Shift)
open R5Global.Level (Slice)
open Grid (Trace Stamp dbl)
open Layer (After Points)
open Fall (Over Single Step Double Mark)
open Wave (peak)
noncomputable section
variable {K j r a u m i : ℕ} {A B : Table} {v y : GeneratedExpr} {z x t d : Cut}
  {cs : List TBMS.Native.Column} {P : Points}

structure Copy (K : ℕ) (v : GeneratedExpr) (t : Cut) (u : ℕ) (y : GeneratedExpr) (x : Cut) (A : Table) (d : Cut) : Prop where
  step : Step K v t y x
  slice : Slice K A
  front : A.take (board y).n = board y
  roll : Grid.Roll (board v) A (u+2) ((board v).n-(u+2))
  cols : (code d).columns = Grid.splice (code x).columns (code t).columns u ((code t).columns.length-u)

theorem Base.move (b : Base K v t u) (q : Trace (board v) (code t).columns P) :
    ∃ y x A d, Copy K v t u y x A d := by
  obtain ⟨B,z,o,p,c⟩ := b.single
  have r := b.pos
  have l : 2 < u+2 := by omega
  have rep := Grid.bare_repetition c b.col (by omega) (by omega)
  obtain ⟨x,c0⟩ := Fall.front_column rep
  have g := o.lower p l.le
  obtain ⟨y,y0⟩ := g.slice.real
  have f : Over K (board y) (board v) := by rw [y0];exact g
  have h : Stamp (board y) (board v).n 2 2 := by rw [y0];exact Stamp.pop p (b.stamp.same (o.same p.left))
  have k := Wave.root_zero q
  have o0 := Trace.mark f.size (f.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code t).columns P by rw [f.front];exact q) h k k
  have u0 : Nest.Level K (board y) x := by
    refine ⟨?_,o0.chain,f.slice.attached,Grid.solve _ o0 c0⟩
    have k0 := p.left
    rw [← take_take _ (by omega : 5 ≤ (board v).n),f.front,b.level.front]
  refine ⟨y,x,term p 1,child z 1,⟨b.level,f,h,TBMSY.BTBMS.NER.Raw.Scope.cols_inj c0,u0⟩,
    Shift.term_slice o.slice o.size p l.le 1,?_,?_,?_⟩
  · rw [f.size,Move.lower,y0]
  · have e := Grid.roll p l 0;rw [term_zero,o.front] at e;exact e
  rw [rep.2,rep.1,c0]

namespace Copy
variable (c : Copy K v t u y x A d)
include c

theorem head : (code x).columns = (code t).columns ++ [dbl 0 0] := by
  rw [c.step.col,TBMS.Native.Expr.columns];rfl

theorem width : (code x).columns.length = (code t).columns.length + 1 := by
  rw [c.head,List.length_append];rfl

theorem size : (board y).n = (board v).n+1 := c.step.over.size

theorem word : u+2+1+((board v).n-(u+2)) = (board y).n := by
  have h := c.roll.length
  have k := congrArg Table.n c.front;rw [take_n,c.size] at k;rw [c.size];omega

theorem root : OneY.Normalization.push (u+2) ((board v).n-(u+2)) (u+2) = (board v).n := by
  have h := c.word;rw [c.size] at h;rw [push_at];omega

omit c in
theorem count (l : u < (code t).columns.length) :
    TBMSY.BTBMS.NER.bump u ((code t).columns.length-u) u = (code t).columns.length := by
  rw [TBMSY.BTBMS.NER.bump,if_neg (lt_irrefl _)];omega

end Copy
end
end R5Series.Figure.Gate.Cycle
