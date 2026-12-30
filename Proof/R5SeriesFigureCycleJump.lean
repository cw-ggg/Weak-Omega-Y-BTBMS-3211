import R5SeriesFigureCycleRoll

/-! 相邻两次展开正好进行一次完整 ε 迭代上确界运算。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Trace dbl Stamp)
open Layer (Points)
open Fall (Over four Step)
open Nest (Level Matched)
open R5Global.Exponents (Shift)
open Wave (peak)
variable {K j n a u m : ℕ} {v y w : GeneratedExpr} {z x t : Cut}

noncomputable section

def Jump (K : ℕ) (s : Data) := ∃ v z y x w t, s = raw v z ∧ Wave.End K v z y x w t

theorem Jump.matched {s : Data} (b : Jump K s) : Matched K s ∧ Matched K (peak s) := by
  obtain ⟨_,_,_,_,_,_,rfl,h⟩ := b
  exact ⟨⟨_,_,rfl,h.base⟩,⟨_,_,h.value,h.level_last⟩⟩

theorem extend (b : Level K (board v) z) (c : ∃ P, Trace (board v) (code z).columns P)
    (d : R5Global.Level.Slice K (board w)) (l : (board w).n = (board v).n+2)
    (e : (board w).take (board v).n = board v) (f : Stamp (board w) (board v).n 2 2)
    (g : (board w).Peak ((board v).n+1) G (board v).n)
    (h : (code t).columns = (code z).columns ++ [dbl 0 0,R5PointAnchor.bare ((code z).columns.length+1)]) :
    ∃ y x, Wave.End K v z y x w t := by
  obtain ⟨P,o⟩ := c
  have root := Wave.root_zero o
  have k : 5 ≤ (board v).n := by
    have z := congrArg Table.n b.front;rw [take_n,begin_n (by omega)] at z;omega
  let y : GeneratedExpr := ⟨_,w.property.take ((board v).n+1)⟩
  have yc : board y = (board w).take ((board v).n+1) := code_take _ _
  have z0 : ((code z).snoc R5PointAnchor.duo).columns <+: (code t).columns := by
    rw [h,TBMS.Native.Expr.columns];exact ⟨[_],by rw [List.append_assoc];rfl⟩
  obtain ⟨x,xc,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen _) z0)
  have u : Over K (board y) (board v) := by
    rw [yc];exact ⟨Shift.cut d (by omega),by rw [take_n];omega,by rw [take_take _ (Nat.le_succ _),e]⟩
  have y0 : Stamp (board y) (board v).n 2 2 := by
    rw [yc];exact f.same (take_same _ _ (Nat.lt_succ_self _)).symm
  have z1 : (code t).columns = (code x).columns ++ [R5PointAnchor.bare ((code z).columns.length+1)] := by
    rw [xc,TBMS.Native.Expr.columns,List.append_assoc,h];rfl
  have o1 : Over K (board w) (board y) := ⟨d,by rw [u.size,l],by rw [u.size,yc]⟩
  have x0 : (board w).Peak (board y).n G (board v).n := by rw [u.size];exact g
  have d0 := Trace.mark u.size (u.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code z).columns P by rw [u.front];exact o) y0 root root
  have h0 : Level K (board y) x := by
    refine ⟨by rw [← take_take _ k,u.front,b.front],d0.chain,u.slice.attached,Grid.solve _ d0 ?_⟩
    rw [xc,TBMS.Native.Expr.columns];rfl
  exact ⟨_,_,⟨⟨b,u,y0,xc,h0⟩,⟨_,o,root⟩,_,_,o1,x0,z1⟩,o1,x0,z1⟩

namespace Source
variable (b : Source K v z a u y x)
include b

theorem step (n : ℕ) : ∃ w t, Wave.End K (OmegaY.PTO.child y n) (child x n)
    w t (OmegaY.PTO.child y (n+1)) (child x (n+1)) := by
  apply extend _ _ _ _ _ _ _ (b.copy n).1 <;> rw [native y b.over.size b.head]
  · exact b.fixed n
  · exact b.path n
  · exact b.real _
  · rw [native y b.over.size b.head];exact (b.periodic n).length
  · rw [native y b.over.size b.head];exact b.copied n
  · rw [native y b.over.size b.head];exact b.mark_at n
  rw [native y b.over.size b.head];exact b.last_at n

end Source
end
end R5Series.Figure.Gate.Cycle
