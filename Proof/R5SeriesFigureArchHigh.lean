import R5SeriesFigureArchPeak

/-! 没有紧邻双零父号位的限制时，选择任意不超过原父号的双零父号祖先并复制。 -/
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
open Cycle (Copy)

theorem far_high {d : Cut} {P : Points} {m : ℕ} (c : Copy K v t r y x A d)
    (p0 : Trace (board v) (code t).columns P) (s0 : P m.succ.succ m) (g : m ≤ r)
    (f : Stamp (board v) (r+2+1) (r+2) (m+2)) (e : (code t).columns[r+1]? = some (dbl r m)) :
    High K (raw v t) := by
  have k := Wave.root_zero p0
  have n := Trace.mark c.size (c.step.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code t).columns P by rw [c.step.over.front];exact p0)
    c.step.mark k k
  rw [← c.head] at n
  have d0 : Fall.Double K (board y) (code x).columns (board v).n 2 (code t).columns.length 0 := by
    refine ((c.second f e).flatten n ?_).1
    rcases g.eq_or_lt with rfl|g
    · have q := (List.getElem?_eq_some_iff.mp e).1
      rw [c.root,Cycle.Copy.count (by omega : m < (code t).columns.length)]
      exact .inr ⟨rfl,rfl⟩
    rw [push_left (by omega : m+2 < r+2),TBMSY.BTBMS.NER.bump,if_pos g]
    exact .inl s0
  obtain ⟨B,u,o,w,q⟩ := d0
  obtain ⟨b0,rfl⟩ := o.slice.real
  exact ⟨_,_,_,_,_,_,rfl,c.step,⟨_,p0,k⟩,o,w,q⟩

theorem high (f : Mark K j r p s) (h : ¬ Near j r p) : High K s := by
  have w0 := (f.occ.window f.roof f.pos).before f.limit.matched.1.rank
  obtain ⟨v,t,b,cs,rfl,o⟩ := Cycle.deck f
  obtain ⟨i,w,n⟩ := o.base
  obtain ⟨P,c,z0⟩ := o.trace
  obtain ⟨w',d,A,d',z⟩ := n.move c
  have he := o.early
  rcases (show i+1 ≤ j by omega).eq_or_lt with rfl|u0
  · have eq0 : i = r := by omega
    subst i
    have q0 : (cols p)[r]? = some (dbl 0 0) := by
      rw [← List.getElem?_take_of_lt he,← w0,List.getElem?_take_of_lt he];exact n.col
    exact (h ⟨rfl,All.left_dbl q0⟩).elim
  obtain ⟨j',y0,n',d0,e0⟩ := o.following n u0
  exact far_high z c (z0 y0 (by omega)) n' d0 e0

theorem High.matched (b : High K s) : Matched K (peak s) := by
  obtain ⟨_,_,_,_,_,_,rfl,f⟩ := b;exact ⟨_,_,f.eq,f.level⟩

theorem before (s : Data) {h : ℕ} (w : 4 < h) :
    (peak s).1 < s.1 ++ [h] := by
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel w) s.1)

theorem High.short (b : High K s) (f : Mark K j r p s) : Short K (peak s) := by
  obtain ⟨t,d,g,_⟩ := f.expansion
  have l := (lt b.matched.rank (d.matched f.roof f.pos).rank).mp (by rw [g];exact before s f.height)
  obtain ⟨_,q,h,rfl⟩ := d
  exact ⟨.matched b.matched,l.trans ((occupy f.roof f.pos q h).2.trans (All.double f.roof.good).below)⟩

end
end R5Series.Figure.Gate.Arch
