import R5ZChainStopTail

/-! 命中时所有失败母表在 C 以下或等于 C。后继命中迫使同母表上的份数趋于无穷。 -/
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
variable {T : Table} {p n i j : ℕ} {q : T.Peak p (bare 4 1) 4} {y t : Cut} {α : Ordinal.{0}}

theorem single_gap : Uniform ↔ ∃ i j T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ y n t,
    Failure i j q y n t ∧ R C < wt 4 T := by
  constructor
  · intro u
    obtain ⟨i,j,T,p,q,y,n,h⟩ := uniform_iff.mp u
    obtain ⟨t,b⟩ := h j le_rfl
    exact ⟨_,_,_,_,_,_,_,_,b,h.gap.2.trans_eq (coordinates b).2.2⟩
  rintro ⟨_,_,_,_,_,_,_,_,v,k⟩
  exact gap_iff.mpr ⟨_,(ticket_gap v).1.trans (ceiling v),k.trans_eq (coordinates v).2.2.symm⟩

theorem hit_tail : Hit ↔ ∃ i J, ∀ j ≥ J, ∃ T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ y n t,
    Failure i j q y n t ∧ wt 4 T ≤ R C := by
  constructor
  · intro u
    obtain ⟨i,J,k⟩ := tail.mp (dichotomy.mpr (.inl u))
    refine ⟨i,J,fun j e => ?_⟩
    obtain ⟨_,_,_,_,_,_,v⟩ := k j e
    exact ⟨_,_,_,_,_,_,v,le_of_not_gt (fun z => disjoint (single_gap.mpr ⟨_,_,_,_,_,_,_,_,v,z⟩) u)⟩
  rintro ⟨i,J,k⟩
  have b : R C < rho (left 0) := by
    apply tail.mpr;refine ⟨i,J,fun j e => ?_⟩
    obtain ⟨_,_,_,_,_,_,v,_⟩ := k j e
    exact ⟨_,_,_,_,_,_,v⟩
  rcases dichotomy.mp b with h|h
  · exact h
  obtain ⟨_,_,_,_,_,_,_,f⟩ := uniform_iff.mp h
  obtain ⟨K,m⟩ := Cap.room f.window.1
  obtain ⟨T,_,_,_,_,_,v,d⟩ := k (J+K) (by omega)
  obtain ⟨_,_,rfl,_⟩ := f.forced v (m.trans_le ((R5PointAnchor.increasing Cap.active).monotone (Nat.le_add_left K J)))
  obtain ⟨_,a⟩ := f _ le_rfl
  exact (d.not_gt (f.gap.2.trans_eq (coordinates a).2.2)).elim

theorem at_successor (u : Chart T) (h : wt 4 T = R C) (e : wt 5 T = Order.succ α) (N : ℕ) :
    ∃ J, ∀ ⦃j⦄, J ≤ j → ∀ ⦃i V d⦄ ⦃w : Table.Peak V d (bare 4 1) 4⦄ ⦃y n t⦄,
      Failure i j w y n t → R y = α ∧ V = T ∧ N ≤ n := by
  obtain ⟨p,f,b,z,m⟩ := high u e
  obtain ⟨J,r⟩ := Cap.room ((lt_wt (term_step b f le_rfl N)).trans_eq h)
  refine ⟨J,?_⟩
  intro j k i V d w y n t v
  have a := (r.trans_le ((R5PointAnchor.increasing Cap.active).monotone k)).trans_le (floor v)
  have l : convert α < R t := by
    rw [← z,m.value,← term_zero b]
    exact (monotone (earlier b le_rfl (Nat.zero_le N)) le_rfl).trans_lt a
  have s : convert (Order.succ α) = R C := by rw [← e,u.value,h]
  have x := le_antisymm (Order.lt_succ_iff.mp (below_hit s v).1)
    (Order.lt_succ_iff.mp (strict.lt_iff_lt.mp (l.trans (v.deficit.trans (ticket_gap v).2.2))))
  obtain ⟨_,g,o⟩ := Chart.joint ⟨_,v.atRow⟩ u
  obtain rfl := unique g o (by rw [(coordinates v).2.1,x,e])
  obtain rfl := Nat.succ.inj (f.symm.trans v.last)
  exact ⟨x,rfl,le_of_not_gt (fun y => a.not_ge (v.deficit.le.trans (monotone (earlier b le_rfl y) le_rfl)))⟩
end R5ZChainStop
