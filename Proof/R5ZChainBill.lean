import R5ZChainBillInterval

/-! 首个不动点、普通比较和首次超价的统一接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5PointAnchor (child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
open Ordinal
variable {i p j n : ℕ} {T : Table} {q : T.Peak p (bare 4 1) 4} {y t : Cut}

theorem endpoints : Order.IsNormal convert ∧ Order.IsNormal loadD ∧
    rho (left 0) = Ordinal.nfp convert 0 ∧ R D = Ordinal.nfp loadD 0 :=
  ⟨normal,normalD,fixed,fixedD⟩

theorem reduction : rho (left 0) ≤ R C ↔ ¬ Hit ∧ ¬ Uniform := by
  rw [← not_lt,dichotomy,not_or]

theorem test : rho (left 0) ≤ R C ↔
    ∀ T, Chart T → ∀ p, T.n = p+1 → T.Peak p (bare 4 1) 4 → wt 5 (T.take p) < R C → wt 4 T < R C :=
  full_high (live_limit Cap.active)

theorem defect (l : 0 < j) (h : rho (row 0 i) < R (child C j)) (b : Failure i j q y n t) :
    ∃ V u c α z r g a, ∃ v : Table.Peak V u g a,
      Surface i j V u c α z r v ∧ R z < wt 4 V ∧ Reach 4 V (term q (n+1)) ∧ R z ≤ R t ∧
      ∃ k W d x w, (∀ m ≤ k, wt 4 (term v m) ≤ R (child z (m+1))) ∧
        Stop (activeRoot r a u k) (cutoff r a u k) W (child z (k+1)) d (j+1+(k+1)) x w ∧
        Reach (cutoff r a u k) W (term v (k+1)) ∧ R w ≤ R (child z (k+2)) := by
  obtain ⟨_,_,_,_,_,m,v,k,_⟩ := failure h b
  obtain ⟨_,_,_,_,f⟩ := surface l m.book m.moved m.bareHead m.small m.path
  exact ⟨_,_,_,_,_,_,_,_,_,f,m.over,v,k,f.outside l m.over⟩

theorem upper (h : ∀ i, rho (row 0 i) < R C →
    ∃ j, 2 ≤ j ∧ rho (row 0 i) < R (child C j) ∧ ¬ Missing i j) : rho (left 0) ≤ R C := by
  rw [left,← Blocks.cofinal _ _ (by decide)]
  apply Ordinal.iSup_le;intro i
  suffices k : rho (row 0 i) < R C from k.le
  induction i with
  | zero => rw [Zero.row_zero];exact R5ZChainNested.result
  | succ i ih =>
    obtain ⟨_,f,v,k⟩ := h _ ih
    exact (advance f v k).trans (R5PointAnchor.smaller Cap.active.ne _)
end R5ZChainBill
