import R5ZChainStopCases

/-! 固定跳区间中的剩余表。前一份逐列保留，不把上确界处的相等偷换为严格比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T U : Table} {p n i j : ℕ} {q : T.Peak p (bare 4 1) 4}
  {y t : Cut} {α κ : Ordinal.{0}}

structure Inside (κ : Ordinal.{0}) (q : T.Peak p (bare 4 1) 4) (n : ℕ) (U : Table) : Prop where
  path : Reach 4 U (term q (n+1))
  rest : Rest κ U
  low : wt 4 (term q n) ≤ κ
  past : border p 4 n < U.n
  before : U.take (border p 4 n) = term q n

theorem inside (u : place i T) (w : T.n = p+1) (l : wt 4 (term q n) ≤ κ)
    (h : κ < wt 4 (term q (n+1))) : ∃ U, Inside κ q n U := by
  obtain ⟨V,v,s,k,_⟩ := between u w l h
  obtain ⟨U,t,b⟩ := residual (v.trans ((path_four u).head (term_step q w le_rfl _))) s k
  have m := t.trans v
  obtain ⟨d,e⟩ := later q m (l.trans_lt b.over)
  exact ⟨_,m,b,l,d,e⟩

theorem recorded (b : Failure i j q y n t) :
    ∃ U, Inside (R t) q n U ∧ convert (R y) < R t ∧ R t < wt 4 U ∧
      wt 4 U < convert (Order.succ (R y)) ∧ ¬ Chart U := by
  obtain ⟨U,v⟩ := inside b.atRow b.last (prior_paid b).le b.deficit
  obtain ⟨l,_,h⟩ := ticket_gap b
  have u := (monotone v.path le_rfl).trans_lt h
  exact ⟨_,v,l,v.rest.over,u,fun d => not_chart (l.trans v.rest.over) u d rfl⟩

theorem crossing (b : R C < rho (left 0)) :
    ∃ α i T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ n U,
      place i T ∧ T.n = p+1 ∧ wt 5 (T.take p) = α ∧ Order.succ α < R C ∧
      (Hit ↔ convert α = R C) ∧ (Uniform ↔ convert α < R C) ∧
      Inside (R C) q n U ∧ convert α ≤ R C ∧ R C < wt 4 U ∧
      wt 4 U < convert (Order.succ α) ∧ ¬ Chart U := by
  obtain ⟨α,h,l,v,_⟩ := first_cross b
  obtain ⟨T,c,m⟩ := chart_range.mpr (h.trans b)
  obtain ⟨p,w,q,e,u⟩ := high c m
  have low : wt 4 (T.take p) = convert α := by rw [← e,u.value]
  have hi : wt 4 T = convert (Order.succ α) := by rw [← m,c.value]
  obtain ⟨n,k,f⟩ := first q w le_rfl (low.trans_le l) (v.trans_eq hi.symm)
  obtain ⟨i,d⟩ := c
  obtain ⟨U,t⟩ := inside d w k f
  have z := (monotone t.path le_rfl).trans_lt ((lt_wt (term_step q w le_rfl _)).trans_eq hi)
  have eq : Hit ↔ convert α = R C := by
    refine ⟨fun y => l.lt_or_eq.elim (fun r => (disjoint (gap_iff.mpr ⟨_,r,v⟩) y).elim) id,
      fun y => ⟨_,u,low.trans y⟩⟩
  exact ⟨_,_,_,_,q,n,U,d,w,e,h,eq,⟨fun y => l.lt_of_ne (fun s => disjoint y (eq.mpr s)),
    fun r => gap_iff.mpr ⟨_,r,v⟩⟩,t,l,t.rest.over,z,fun j => not_chart (l.trans_lt t.rest.over) z j rfl⟩
end R5ZChainStop
