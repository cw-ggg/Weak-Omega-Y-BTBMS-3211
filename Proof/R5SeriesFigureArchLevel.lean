import R5SeriesFigureArchValue

/-! 新闭段对两侧都是真实生成的，且满秩与局部秩均配对。 -/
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

namespace Link
variable (f : Link K v z y x u b w t)
include f

theorem position : (code x).columns.length = (code z).columns.length+1 := by
  rw [f.step.col,TBMS.Native.Expr.columns,List.length_append];rfl

theorem long : (board y).n < (board w).n := by
  have h := (Zero.slice f.cap).2.2
  have k := f.size;omega

theorem strong : ∃ P, Trace (board w) (code t).columns P ∧ P (board v).n (code z).columns.length := by
  obtain ⟨P,q,h⟩ := f.trace
  have b0 := Trace.mark f.step.over.size (f.step.over.slice.cross (by decide : 0 < 1))
    (show Trace ((board y).take (board v).n) (code z).columns P by rw [f.step.over.front];exact q) f.step.mark h h
  have g : (code x).columns = (code z).columns ++ [dbl 0 0] := by
    rw [f.step.col,TBMS.Native.Expr.columns];rfl
  rw [← g] at b0
  have t0 := Trace.part f.long.le (by rw [f.front];exact b0) f.after
    (show Layer.more P (board v).n (code z).columns.length (board v).n (code z).columns.length from .inr ⟨rfl,rfl⟩) f.rank
  rw [f.out,Socket.out_cols];exact ⟨_,t0,.inr ⟨rfl,rfl⟩⟩

theorem level : Level K (board w) t := by
  obtain ⟨_,q,_⟩ := f.strong
  obtain ⟨_,g⟩ := f.bridge
  have h := congrArg Table.n f.step.level.front;rw [take_n,begin_n (by omega)] at h
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ (board y).n),f.front,f.step.level.front],q.chain,
    g.attached',Grid.solve _ q rfl⟩

theorem down {u' : GeneratedExpr} {b' : Cut} (m : Short K (raw u' b')) (l : R b' ≤ R b) :
    ∃ w' t', Link K v z y x u' b' w' t' := by
  obtain ⟨_,g⟩ := f.bridge
  obtain ⟨_,_,o,r⟩ := g.descend (l.trans_eq (Zero.slice f.cap).2.1.symm)
  obtain ⟨a,rfl⟩ := o.real
  obtain ⟨w',rfl⟩ := o.image
  obtain rfl := Zero.identified (y:=a) ⟨o.real,o.base,o.attached⟩ m.1 r
  obtain ⟨t',_,e⟩ := Rows.shrink (by rw [f.position];omega) f.out l
  refine ⟨w',t',f.step,f.trace,m,⟨_,o⟩,?_,e⟩
  have k := (Zero.slice m).2.2
  have eq := (o.front k).trans (g.front (Zero.slice f.cap).2.2).symm
  exact (show (board w').take (board y).n = (board w).take (board y).n by
    rw [← take_take _ (Nat.le_succ (board y).n),eq,take_take _ (Nat.le_succ _) ]).trans f.front

end Link

namespace Holds
variable (f : Holds K s q)
include f

theorem before : Fall.Floor K s := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_,k⟩ := f
  exact ⟨_,_,rfl,k.step.base,k.trace,_,_,k.step.over,k.step.mark,by rw [k.step.col,TBMS.Native.Expr.columns];rfl⟩

theorem matched : Matched K (roof s q) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,k⟩ := f;exact ⟨_,_,k.eq,k.level⟩

theorem cap : Short K q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,k⟩ := f;exact k.cap

theorem down (m : Short K p) (l : p.2 ≤ q.2) : Holds K s p := by
  obtain ⟨v,z,y,x,u,b,w,t,rfl,rfl,k⟩ := f
  obtain ⟨u',b',rfl,_⟩ := m.1
  obtain ⟨_,_,d⟩ := k.down m (le_of_not_gt fun h => l.not_gt ((Nest.rank_lt _ _).mp h))
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,d⟩

end Holds
end
end R5Series.Figure.Gate.Arch
