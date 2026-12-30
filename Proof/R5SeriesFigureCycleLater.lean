import R5SeriesFigureCycleMove

/-! 新双头后接另一公开双头时，下降其第二父号到零并进入双列迭代。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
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
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open OneY.Normalization (push)
noncomputable section
variable {K j r a u m i : ℕ} {A B : Table} {v y : GeneratedExpr} {z x t d : Cut}
  {cs : List TBMS.Native.Column} {P : Points}

namespace Copy
variable (c : Copy K v t u y x A d)
include c

theorem fixed_column (e : (code t).columns[u+1]? = some (dbl u m)) :
    ∃ f : Cut, (code f).columns = (code x).columns ++ [dbl (code t).columns.length
      (TBMSY.BTBMS.NER.bump u ((code t).columns.length-u) m)] := by
  obtain ⟨l,y0⟩ := List.getElem?_eq_some_iff.mp e
  let a0 := dbl (code t).columns.length (TBMSY.BTBMS.NER.bump u ((code t).columns.length-u) m)
  have h : ((code x).snoc a0).columns <+: (code d).columns := by
    rw [c.cols,Grid.splice,List.drop_eq_getElem_cons l,y0,List.map_cons,Grid.new_dbl,
      count (by omega : u < (code t).columns.length),TBMS.Native.Expr.columns]
    exact ⟨_,by rw [List.append_assoc];rfl⟩
  obtain ⟨f,k,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen _) h)
  exact ⟨_,by rw [k,TBMS.Native.Expr.columns]⟩

theorem second (f : Stamp (board v) (u+2+1) (u+2) (m+2)) (e : (code t).columns[u+1]? = some (dbl u m)) :
    Double K (board y) (code x).columns (board v).n (push (u+2) ((board v).n-(u+2)) (m+2))
      (code t).columns.length (TBMSY.BTBMS.NER.bump u ((code t).columns.length-u) m) := by
  have s := c.roll.stamp (Nat.lt_succ_self _) (c.slice.cross (by decide)) f
  rw [c.word,c.root] at s
  have n := bound s.low
  have p := Table.lt s.low
  have u0 := c.roll.base
  have h := Table.lt f.low
  have k := bound f.low
  obtain ⟨_,a0⟩ := c.fixed_column e
  exact ⟨_,_,⟨Shift.cut c.slice (by omega : 2 ≤ (board y).n+1),by rw [take_n];omega,
    by rw [take_take _ (Nat.le_succ _),c.front]⟩,s.same (take_same _ _ (Nat.lt_succ_self _)).symm,a0⟩

theorem later (p0 : Trace (board v) (code t).columns P) (s0 : P m.succ.succ m) (g : m ≤ u)
    (f : Stamp (board v) (u+2+1) (u+2) (m+2)) (e : (code t).columns[u+1]? = some (dbl u m)) :
    Loop K (peak (raw v t)) := by
  have k := Wave.root_zero p0
  have n := Trace.mark c.size (c.step.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code t).columns P by rw [c.step.over.front];exact p0)
    c.step.mark k k
  rw [← c.head] at n
  refine at_double c.step ⟨_,p0,k⟩ ((c.second f e).flatten n ?_).1
  rcases g.eq_or_lt with rfl|g
  · have q := (List.getElem?_eq_some_iff.mp e).1
    rw [c.root,count (by omega : m < (code t).columns.length)]
    exact .inr ⟨rfl,rfl⟩
  rw [push_left (by omega : m+2 < u+2),TBMSY.BTBMS.NER.bump,if_pos g]
  exact .inl s0

end Copy
end
end R5Series.Figure.Gate.Cycle
