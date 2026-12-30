import R5SeriesFigureInfinite

/-! 接入闭段只使用弱侧局部秩。无须局部点单独保有全秩或者为 ε 数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Affine (num num_take)
noncomputable section
variable {A B C : Table} {K d e r i j n m : ℕ} {y u v : GeneratedExpr} {x t z : Cut} {p q : Data}

structure Inner (K : ℕ) (v : GeneratedExpr) (z : Cut) : Prop where
  front : v.val.val.take 4 = Program.v K
  linked : Linked (board v) 2 (board v).n
  attached : Attached (board v) 0 2
  eq : wt 2 (board v) = R z
  ready : Ready (code z).columns

def Local (K : ℕ) (p : Data) := ∃ v z, p = raw v z ∧ Inner K v z

theorem Level.inner (s : Level K (board v) z) : Inner K v z := by
  refine ⟨?_,s.linked,s.attached,s.fixed.eq,s.fixed.ready⟩
  have t := congrArg (List.take 4) s.header
  rw [List.take_take] at t;exact t

theorem Matched.localRank (s : Matched K p) : Local K p := by
  obtain ⟨v,z,rfl,l⟩ := s;exact ⟨_,_,rfl,l.inner⟩

theorem Inner.wide (s : Inner K v z) : 4 ≤ (board v).n := by
  have e := congrArg List.length s.front
  rw [List.length_take] at e
  change min 4 v.val.val.length = 4 at e
  rw [board,code_n,len];omega

theorem Inner.header (s : Inner K v z) : num v.val.val 2 = 2 := by
  rw [← num_take _ (by decide : 2 < 4),s.front];rfl

theorem Inner.base (s : Inner K v z) : (board v).take 2 = R5Series.base (K+2) := by
  have e : OmegaY.Expansion.Dynamics.take v.val 2 = (OmegaY.PTO.root (K+2)).val := by
    apply Subtype.ext
    have u := congrArg (List.take 2) s.front
    rw [List.take_take] at u;exact u
  rw [board,← code_take,e];rfl

theorem Inner.determined (l : Inner K v z) (a : Attached (board u) 0 2)
    (b : (board u).take 2 = R5Series.base (K+2)) (h : wt 2 (board u) = R z) : u = v := by
  apply Ordinal.typein_injective OmegaY.PTO.Before
  change OmegaY.PTO.rho u = OmegaY.PTO.rho v
  rw [← core,← core,wt_power (cross_zero _ _) (by decide : 0 < 2) a,
    wt_power (cross_zero _ _) (by decide : 0 < 2) l.attached,b,l.base,h,l.eq]

theorem Bridge.receive (b : Bridge K e r C A B) (l : Inner K v z)
    (t : R z ≤ wt 2 A) : ∃ u, Bridge K e r C (board v) (board u) := by
  obtain ⟨D,E,f,h⟩ := b.descend t
  obtain ⟨u,rfl⟩ := f.image
  obtain ⟨w,rfl⟩ := f.real
  rw [l.determined f.attached f.base h] at f
  exact ⟨_,f⟩

theorem Local.tier (s : Local K p) : tierY p.1 = K := by
  obtain ⟨v,z,rfl,l⟩ := s
  change v.val.val[1]?.getD 0 - 4 = K
  rw [← List.getElem?_take_of_lt (by decide : 1 < 4),l.front]
  change K+4-4=K;omega

end
end R5Series.Figure.Nest
