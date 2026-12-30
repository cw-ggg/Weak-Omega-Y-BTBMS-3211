import R5SeriesFigureArchLadder

/-! 首个闭段的可用指标界既充分也必要。 -/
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
open Ordinal
open scoped Ordinal
variable {c d : Data}

theorem Holds.le (f : Holds K s c) : c.2 ≤ (roof s c).2 := by
  obtain ⟨_,_,_,_,_,b0,_,t0,rfl,rfl,k⟩ := f
  obtain ⟨α,e⟩ := coord k.step.base.fixed.fixed
  rw [k.eq]
  have h : R b0 ≤ R t0 := by
    rw [price K _ k e]
    exact ((right_le_opow _ one_lt_omega0).trans le_add_self).trans normal.strictMono.le_apply
  exact le_of_not_gt fun g => h.not_gt ((Nest.rank_lt _ _).mpr g)

theorem Loop.same (u0 : Loop K s c d) (h : Holds K s (bump c)) : d.2 = (roof s (bump c)).2 := by
  have v0 := (u0.all 0).cap
  obtain ⟨u,b,rfl,k⟩ := Zero.real v0
  obtain ⟨_,b1,e,_⟩ := Zero.real k.bump
  obtain ⟨v,z,_,_,_,_,_,_,rfl,f,k0⟩ := h
  obtain ⟨α,w0⟩ := coord k0.step.base.fixed.fixed
  obtain ⟨_,_,rfl,_,l⟩ := u0.price w0
  have g := Arch.price K _ k0 w0
  rw [f,k0.eq]
  have m := (Nest.raw_inj (f.symm.trans e)).2
  rw [m,Zero.bump_rank e] at g
  rw [Anchor.eq_rank (l.trans g.symm)];rfl

theorem allowed (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) :
    Holds K (pack j r p q) c ↔ Short K c ∧ c.2 < (boundAt j r p q).2 := by
  refine ⟨fun h => ⟨h.cap,?_⟩,fun ⟨m,u0⟩ => ((initial_zone a0 g d0 l).allows m u0).head⟩
  unfold boundAt;split
  · rename_i w0
    apply lt_of_not_ge;intro u0
    have k := h.down d0.bump u0
    have e := (immediate a0 g d0 l w0).same k
    exact (before_bump a0 g d0 l).not_gt (e.trans_lt (prefix_ord k List.prefix_rfl))
  exact h.le.trans_lt (prefix_ord h List.prefix_rfl)

theorem allowed_stack (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) :
    Stack K (pack j r p q) c ↔ Short K c ∧ c.2 < (boundAt j r p q).2 :=
  ⟨fun h => (allowed a0 g d0 l).mp h.head,fun ⟨m,u0⟩ => (initial_zone a0 g d0 l).allows m u0⟩

end
end R5Series.Figure.Gate.Arch
