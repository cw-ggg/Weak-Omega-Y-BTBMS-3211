import R5ZChainStopHit

/-! 只用票据的失败位置区分两侧，无须比较失败母表和端点的秩。 -/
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
variable {T : Table} {p n i j : ℕ} {q : T.Peak p (bare 4 1) 4} {y t : Cut}

def Occurs (i j : ℕ) (T : Table) (n : ℕ) := ∃ p, ∃ q : T.Peak p (bare 4 1) 4, ∃ y t, Failure i j q y n t

theorem repeats_iff : Uniform ↔ ∃ i T n, ∀ J, ∃ j ≥ J, Occurs i j T n := by
  constructor
  · intro u
    obtain ⟨i,j,T,p,q,y,n,h⟩ := uniform_iff.mp u
    refine ⟨i,T,n,fun J => ?_⟩
    obtain ⟨_,a⟩ := h (j+J) (by omega)
    exact ⟨_,by omega,_,_,_,_,a⟩
  rintro ⟨i,T,n,u⟩
  obtain ⟨_,_,p,q,y,t,v⟩ := u 0
  have a : R C ≤ wt 4 (term q (n+1)) := by
    by_contra! z
    obtain ⟨J,e⟩ := Cap.room z
    obtain ⟨j,k,_,_,_,_,h⟩ := u J
    obtain rfl := Nat.succ.inj (v.last.symm.trans h.last)
    exact (e.trans_le (((R5PointAnchor.increasing Cap.active).monotone k).trans (floor h))).asymm h.deficit
  exact single_gap.mpr ⟨_,_,_,_,_,_,_,_,v,a.trans_lt (lt_wt (term_step q v.last le_rfl _))⟩

theorem escape : Hit ↔ ∃ i, ∀ L : Finset (Table × ℕ), ∃ J, ∀ j ≥ J,
    ∃ T n, Occurs i j T n ∧ (T,n) ∉ L := by
  classical
  constructor
  · intro h
    obtain ⟨i,j,k⟩ := tail.mp (dichotomy.mpr (.inl h))
    refine ⟨i,fun L => ?_⟩
    have d : ∀ a : Table × ℕ, ∃ J, ∀ l ≥ J, ¬ Occurs i l a.1 a.2 := by
      intro a
      by_contra! r
      exact disjoint (repeats_iff.mpr ⟨_,_,_,r⟩) h
    choose f e using d
    refine ⟨j+L.sup f,fun m b => ?_⟩
    obtain ⟨T,_,_,_,n,_,v⟩ := k m (by omega)
    have y : Occurs i m T n := ⟨_,_,_,_,v⟩
    exact ⟨_,_,y,fun z => e (T,n) m ((Finset.le_sup z).trans (by omega)) y⟩
  rintro ⟨i,d⟩
  obtain ⟨j,u⟩ := d ∅
  have b : R C < rho (left 0) := by
    refine tail.mpr ⟨i,j,fun m k => ?_⟩
    obtain ⟨_,_,⟨_,_,_,_,v⟩,_⟩ := u m k
    exact ⟨_,_,_,_,_,_,v⟩
  rcases dichotomy.mp b with h|h
  · exact h
  obtain ⟨_,_,T,_,_,_,n,f⟩ := uniform_iff.mp h
  obtain ⟨J,m⟩ := d {(T,n)}
  obtain ⟨K,e⟩ := f.eventually
  obtain ⟨_,_,⟨_,_,_,_,v⟩,z⟩ := m (J+K) (by omega)
  obtain ⟨_,_,a⟩ := e (J+K) (by omega)
  obtain ⟨_,_,rfl,_,rfl,_⟩ := a v
  exact (z (Finset.mem_singleton_self _)).elim
end R5ZChainStop
