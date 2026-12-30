import R5SeriesFigureCycleLater

/-! 双零父号公开位紧邻出口时，秩一已是一组两列。更高的指标在复制之后仍完整保留。 -/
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
  {cs : List TBMS.Native.Column} {P : Points} {p s : Data}

namespace Deck
variable (b : Deck K (u+1) u v t z cs)
include b

theorem first (h : R z = 1) (k : Base K v t u) : Loop K (raw v t) := by
  have l : wt (u+1+2) (board v) = Order.succ 0 := by rw [b.local_eq,h,Order.succ_eq_add_one,zero_add]
  obtain ⟨i,p0,n,r,f⟩ := b.after.succ l
  have w : i = u+1+2 := p0.antisymm' (le_of_not_gt fun l => (wt_pos (d:=u+1+2) (A:=(board v).take i)
    (by rw [take_n];omega)).ne' r)
  subst i
  have g := b.out
  rw [ordinary_one h,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,
    List.nil_append,List.map_cons,List.map_nil,Socket.port_nil] at g
  obtain ⟨P,c,y0⟩ := b.trace
  obtain ⟨A,d,o,e,r⟩ := k.single
  obtain ⟨y,rfl⟩ := o.slice.real
  have h0 := k.pos
  refine ⟨_,_,_,_,_,_,rfl,k.level,⟨_,c,y0 (.inr k.pos) (Nat.lt_succ_self _)⟩,
    ⟨by omega,by omega,n,?_,k.stamp,f,k.col,?_⟩,o,e,r⟩
  · rw [g,List.length_append,b.size];rfl
  rw [g,← b.size,List.getElem?_concat_length,b.size]

theorem adjacent (c : Copy K v t u y x A d) (h : 1 < R z) : Loop K (peak (raw v t)) := by
  obtain ⟨P,o,_⟩ := b.trace
  have a : u+2+1 = u+1+2 := by omega
  have i : u+2 < u+1+2 := by omega
  have e := c.roll.after i b.after
  have w := c.word
  rw [a] at w
  have g := R5Series.Gate.move_rank c.roll.move c.roll.length i.le (by omega) b.after.cross e.cross
  rw [w,c.root] at e
  rw [w,b.local_eq] at g
  refine door c.step ⟨_,o,Wave.root_zero o⟩ c.slice e c.front g.symm (d:=d) ?_ h
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  have m : u < cs.length := by rw [b.size];omega
  have k : u < (code t).columns.length := by rw [b.out,Socket.run,List.length_append];omega
  have f := Grid.splice_out (b:=(code x).columns) (j:=(code t).columns.length-u) m
    (by rw [c.width];omega) u (code z)
  have q : Grid.splice (code x).columns cs u ((code t).columns.length-u) = (code x).columns := by
    rw [Grid.splice,List.drop_eq_nil_of_le b.size.le,List.map_nil,List.append_nil]
  rw [← b.out,Copy.count k,q] at f
  rw [c.cols,Socket.out_cols];exact f

end Deck

theorem entry (m : Mark K j r p s) : Loop K s ∨ Loop K (peak s) := by
  obtain ⟨v,t,z,cs,rfl,b⟩ := deck m
  obtain ⟨u,w,k⟩ := b.base
  obtain ⟨P,c,f⟩ := b.trace
  obtain ⟨y,x,A,d,q⟩ := k.move c
  have l := b.early
  rcases (show u+1 ≤ j by omega).eq_or_lt with rfl|l0
  · obtain rfl : r = u := by omega
    have g : 1 ≤ R z := by rw [← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr b.pos
    exact g.eq_or_lt.imp (fun h => b.first h.symm k) (fun h => b.adjacent q h)
  obtain ⟨i,e,n,t0,d0⟩ := b.following k l0
  exact .inr (q.later c (f e (by omega)) n t0 d0)

end
end R5Series.Figure.Gate.Cycle
