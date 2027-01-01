import R5ZChainBillOrdinary

/-! 后继输入可以用对方任意有限次迭代支付。两个方向各自等价于相应的端点比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open R5ZChain.HZY
open R5PointAnchor (code child Live)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
open Ordinal
variable {x : Cut} {α β : Ordinal.{0}} {F G : Ordinal.{0} → Ordinal.{0}}

theorem live_limit (h : Live (code x)) : Order.IsSuccLimit (R x) := by
  rcases zero_or_succ_or_isSuccLimit (R x) with e|⟨γ,e⟩|v
  · exact ((zero_le.trans_lt (R5PointAnchor.smaller h.ne 0)).ne e.symm).elim
  · have t : R x ≤ γ := by
      rw [R5PointAnchor.rank_limit h]
      exact Ordinal.iSup_le fun n => Order.lt_succ_iff.mp ((R5PointAnchor.smaller h.ne n).trans_eq e.symm)
    exact (t.not_gt ((Order.lt_succ _).trans_eq e)).elim
  exact v

theorem weak_limit : Order.IsSuccLimit (rho (left 0)) := by
  rcases zero_or_succ_or_isSuccLimit (rho (left 0)) with e|⟨γ,e⟩|v
  · exact ((zero_le.trans_lt seed.2).ne e.symm).elim
  · have t : rho (left 0) ≤ γ := by
      rw [left,← Blocks.cofinal _ _ (by decide)]
      exact Ordinal.iSup_le fun i => Order.lt_succ_iff.mp ((row_lt i).trans_eq e.symm)
    exact (t.not_gt ((Order.lt_succ _).trans_eq e)).elim
  exact v

def Covers (G F : Ordinal.{0} → Ordinal.{0}) :=
  ∀ α, Order.succ α < min (Ordinal.nfp F 0) (Ordinal.nfp G 0) →
    ∃ n : ℕ, F (Order.succ α) < G^[n] (Order.succ α)

theorem compare (f : Order.IsNormal F) (g : Order.IsNormal G)
    (l : Order.IsSuccLimit (Ordinal.nfp G 0)) :
    Ordinal.nfp F 0 ≤ Ordinal.nfp G 0 ↔ Covers G F := by
  constructor
  · intro h α p
    have y := ((f.strictMono (lt_min_iff.mp p).1).trans_eq (Ordinal.nfp_fp f 0)).trans_le h
    by_contra! v
    apply y.not_ge
    exact Ordinal.nfp_le fun n => ((g.strictMono.monotone.iterate n) zero_le).trans (v n)
  intro h
  by_contra! v
  apply v.not_ge
  apply Ordinal.nfp_le_fp f.strictMono.monotone zero_le
  apply f.mem_lowerBounds_upperBounds_of_isSuccLimit l
  rintro _ ⟨α,e,rfl⟩
  have u := l.succ_lt (show α < Ordinal.nfp G 0 from e)
  obtain ⟨n,w⟩ := h _ (lt_min (u.trans v) u)
  have y (n : ℕ) : G^[n] (Order.succ α) < Ordinal.nfp G 0 := by
    induction n with
    | zero => exact u
    | succ n ih => rw [Function.iterate_succ_apply'];exact (g.strictMono ih).trans_eq (Ordinal.nfp_fp g _)
  exact ((f.strictMono (Order.lt_succ _)).trans (w.trans (y n))).le

theorem double_upper : rho (left 0) ≤ R D ↔ Covers loadD convert := by
  rw [fixed,fixedD];exact compare normal normalD (by rw [← fixedD];exact live_limit Height.active)

theorem double_lower : R D ≤ rho (left 0) ↔ Covers convert loadD := by
  rw [fixed,fixedD];exact compare normalD normal (by rw [← fixed];exact weak_limit)

theorem double : rho (left 0) = R D ↔ Covers loadD convert ∧ Covers convert loadD := by
  rw [← double_upper,← double_lower,le_antisymm_iff]
end R5ZChainBill
