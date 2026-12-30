import R5SeriesFigureCycleDeck

/-! 沿第一父号下降仍在原双头前缀内。着陆点的下一列若在前缀内，必为以落点作第一父号的双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Exponents (Shift)
open Grid (Trace Stamp dbl)
open Layer (After Points)
open Fall (Over Single Step Double Mark)
open Wave (peak)
noncomputable section
variable {K j r a u m i : ℕ} {A B : Table} {v y : GeneratedExpr} {z x t : Cut}
  {cs : List TBMS.Native.Column} {P : Points}

structure Base (K : ℕ) (v : GeneratedExpr) (t : Cut) (u : ℕ) : Prop where
  pos : 2 ≤ u
  level : Nest.Level K (board v) t
  stamp : Stamp (board v) (u+2) 2 2
  col : (code t).columns[u]? = some (dbl 0 0)
  single : Single K (board v) (code t).columns (u+2) u

namespace Deck
variable (b : Deck K j r v t z cs)
include b

theorem at_col (l : 2 ≤ u) (s : u < j) : At (board v) (code t).columns u := by
  have m : u < cs.length := s.trans_eq b.size.symm
  exact (b.shape.atCol l m).change (take_same _ _ (by omega : u+2 < j+2))
    (by rw [b.out,Socket.run,List.getElem?_append_left m])

theorem below (l : 2 ≤ u) (h : u < j) (c : Single K (board v) (code t).columns (u+2) u) :
    ∃ i, i ≤ u ∧ Base K v t i := by
  obtain ⟨P,d,g⟩ := b.trace
  induction u using Nat.strong_induction_on with
  | h u ih =>
    obtain ⟨i,m,q,k,w,e⟩ := b.at_col l h
    have m0 := q.order
    have y := Table.lt q.low
    have f := Table.lt q.high
    rcases k with rfl|k
    · obtain rfl : m = 0 := by omega
      exact ⟨_,le_rfl,l,b.level,q,e,c⟩
    obtain ⟨A,x,v0,p,t0⟩ := c
    obtain ⟨_,n⟩ := Fall.front_column (Grid.bare_repetition t0 e (by omega) (by omega))
    have d0 : Double K (board v) (code t).columns (i+2) (m+2) i m :=
      ⟨_,_,v0.lower p (by omega),Stamp.pop p (q.same (v0.same p.left)),n⟩
    obtain ⟨a,h0,b0⟩ := ih i (by omega) k (by omega) (d0.flatten d (g w (by omega))).1.drop
    exact ⟨a,by omega,b0⟩

theorem base : ∃ u, u ≤ r ∧ Base K v t u := b.below b.live b.early b.next

theorem following (c : Base K v t u) (h : u+1 < j) : ∃ m, Public m ∧ m ≤ u ∧
    Stamp (board v) (u+2+1) (u+2) (m+2) ∧ (code t).columns[u+1]? = some (dbl u m) := by
  have n := b.long
  have q := c.pos
  have v0 := Wave.next_edge c.single (by omega)
  obtain ⟨i,m,d,_,l,e⟩ := b.at_col (by omega) h
  rw [show u+1+2 = u+2+1 by omega] at d
  have y := Table.lt d.low
  have f := d.order
  obtain rfl : i=u := by rcases d.limit v0 with ⟨_,l⟩|⟨_,l⟩ <;> omega
  exact ⟨m,l,by omega,d,e⟩

end Deck
end
end R5Series.Figure.Gate.Cycle
