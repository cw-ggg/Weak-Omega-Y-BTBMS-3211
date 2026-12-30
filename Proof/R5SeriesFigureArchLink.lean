import R5SeriesFigureArchCopy

/-! 每次完整复制都重新给出同一个正指标的代换见证。 -/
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
open R5Global.Exponents (Shift)
open Fall (Over)

theorem extend (b0 : Level K (board v) z) (c : ∃ P, Trace (board v) (code z).columns P)
    (d : Slice K (board w)) (e : (board w).take (board v).n = board v)
    (f : Stamp (board w) (board v).n 2 2) (m : Short K (raw u b))
    (g : ∃ C, Bridge K ((board v).n+1) (board v).n C (board u) (board w))
    (h : (code t).columns = Socket.run ((code z).columns ++ [dbl 0 0]) (code z).columns.length (code b)) :
    ∃ y x, Link K v z y x u b w t := by
  obtain ⟨P,o⟩ := c
  have root := Wave.root_zero o
  have k : 5 ≤ (board v).n := by
    have z := congrArg Table.n b0.front;rw [take_n,begin_n (by omega)] at z;omega
  let y : GeneratedExpr := ⟨_,w.property.take ((board v).n+1)⟩
  have yc : board y = (board w).take ((board v).n+1) := code_take _ _
  have z0 : ((code z).snoc R5PointAnchor.duo).columns <+: (code t).columns := by
    rw [h,Socket.run,TBMS.Native.Expr.columns];exact List.prefix_append _ _
  obtain ⟨x,xc,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen _) z0)
  have u0 : Over K (board y) (board v) := by
    have w0 := bound f.low
    rw [yc];exact ⟨Shift.cut d (by omega),by rw [take_n];omega,by rw [take_take _ (Nat.le_succ _),e]⟩
  have y0 : Stamp (board y) (board v).n 2 2 := by
    rw [yc];exact f.same (take_same _ _ (Nat.lt_succ_self _)).symm
  have d0 := Trace.mark u0.size (u0.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code z).columns P by rw [u0.front];exact o) y0 root root
  have h0 : Level K (board y) x := by
    refine ⟨by rw [← take_take _ k,u0.front,b0.front],d0.chain,u0.slice.attached,Grid.solve _ d0 ?_⟩
    rw [xc,TBMS.Native.Expr.columns];rfl
  refine ⟨_,_,⟨b0,u0,y0,xc,h0⟩,⟨_,o,root⟩,m,by rw [u0.size];exact g,by rw [u0.size,yc],?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [xc,Socket.out_cols,TBMS.Native.Expr.columns];exact h

namespace Source
variable (f : Source K u b a i v z y x)
include f

theorem initial : raw v z = raw (OmegaY.PTO.child y 0) (child x 0) := by
  have k : v = OmegaY.PTO.child y 0 := by
    apply Subtype.ext;apply code_injective
    change board v = board _;rw [native y f.over.size f.head,f.ground]
  have h : z = child x 0 := by
    apply R5PointAnchor.code_inj
    exact TBMSY.BTBMS.NER.Raw.Scope.cols_inj f.rep.1.symm
  exact congrArg₂ raw k h

theorem step (n : ℕ) : ∃ y' x', Link K (OmegaY.PTO.child y n) (child x n)
    y' x' u b (OmegaY.PTO.child y (n+1)) (child x (n+1)) := by
  suffices d : Level K (board (OmegaY.PTO.child y n)) (child x n) ∧
      ∃ P, Trace (board (OmegaY.PTO.child y n)) (code (child x n)).columns P by
    apply extend d.1 d.2 _ _ _ f.cap _ (f.copied n) <;> rw [native y f.over.size f.head]
    · exact f.real _
    · rw [native y f.over.size f.head,term_n,term_head]
    · rw [native y f.over.size f.head];exact f.mark _
    rw [native y f.over.size f.head];exact f.moved _
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := Nest.raw_inj f.initial
    rw [← k,← h];exact ⟨f.level,f.trace⟩
  | succ n ih =>
    have d0 : ∃ y' x', Link K (OmegaY.PTO.child y n) (child x n)
        y' x' u b (OmegaY.PTO.child y (n+1)) (child x (n+1)) := by
      apply extend ih.1 ih.2 _ _ _ f.cap _ (f.copied n) <;> rw [native y f.over.size f.head]
      · exact f.real _
      · rw [native y f.over.size f.head,term_n,term_head]
      · rw [native y f.over.size f.head];exact f.mark _
      rw [native y f.over.size f.head];exact f.moved _
    obtain ⟨_,_,k⟩ := d0
    obtain ⟨_,q,_⟩ := k.strong;exact ⟨k.level,_,q⟩

end Source
end
end R5Series.Figure.Gate.Arch
