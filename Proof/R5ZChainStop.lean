import R5ZChainStopReturn

/-! 在上游首个不动点口径下的两个端点判据，以及命中时的第一正份。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal

theorem hit_iff : Hit ↔ ∃ i T p, ∃ q : Table.Peak T p (bare 4 1) 4,
    place i T ∧ T.n = p+1 ∧ wt 4 (term q 0) = R C ∧ ∃ U, Inside (R C) q 0 U ∧ ¬ Chart U := by
  constructor
  · intro h
    obtain ⟨α,i,T,p,q,n,U,v,w,y,_,e,_,b,_,_,_,m⟩ := crossing (dichotomy.mpr (.inl h))
    have f : wt 4 (term q 0) = R C := by
      rw [term_zero,← (Chart.edge ⟨_,v⟩ (.take w q.left)).value,y];exact e.mp h
    have z : n = 0 := by
      by_contra! u
      have t := monotone (earlier q le_rfl (show 1 ≤ n by omega)) le_rfl
      exact (term_inc q le_rfl 0).not_ge (t.trans (b.low.trans_eq f.symm))
    subst n;exact ⟨_,_,_,q,v,w,f,U,b,m⟩
  rintro ⟨_,_,_,q,v,w,e,_⟩
  rw [term_zero] at e;exact ⟨_,Chart.edge ⟨_,v⟩ (.take w q.left),e⟩

theorem reduction : Hit ∨ Uniform ↔
    ∃ i U, Reach 4 U (Blocks.B 0 (i+1)) ∧ Rest (R C) U := by
  rw [← dichotomy];exact test knownC.1.le

theorem upper : rho (left 0) ≤ R C ↔
    ∀ i U, Reach 4 U (Blocks.B 0 (i+1)) → ¬ Rest (R C) U := by
  rw [← not_lt,test knownC.1.le];simp

theorem equal_D : rho (left 0) = R D ↔ Covers convert loadD ∧
    ∀ i U, Reach 4 U (Blocks.B 0 (i+1)) → ¬ Rest (R D) U := by
  rw [← double_lower,eq_comm,le_antisymm_iff]
  conv => lhs;rhs;rw [← not_lt,test knownD.1.le]
  simp
end R5ZChainStop
