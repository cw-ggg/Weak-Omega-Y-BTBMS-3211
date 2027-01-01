import R5ZChainArmsMarker

/-! 只需要第一支号无界。其余两个支号可任取，包括固定为 0、1。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open R5ZChain R5ZChain.HZY
open R5ZChain.HZY.Zero (arm root arm_size tip row_rank row_zero)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.PTO (rho child)
open Ordinal

theorem base_rank : wt 4 (R5Series.board (R5ZChain.branch 0 0)) = rho (R5ZChain.branch 0 0) := by
  have e := row_rank 0;rw [row_zero] at e;exact e

theorem arms_sup : (⨆ n, wt 4 (R5Series.board (arm n))) = rho (R5ZChain.branch 0 0) := by
  rw [← base_rank,wt_limit root.2 root.1 (by decide)]
  exact congrArg iSup (funext fun n => congrArg (wt 4) (R5Series.native _ root.1 root.2 n))

theorem arm_cut (n : ℕ) : (R5Series.board (arm (n+1))).take (7+n*2) = R5Series.board (arm n) := by
  rw [arm,arm,R5Series.native _ root.1 root.2,R5Series.native _ root.1 root.2]
  exact term_head root.2 n

theorem third_pre (n m k : ℕ) : (R5Series.board (third (n+1) m k)).take (7+n*2) = R5Series.board (arm n) := by
  rw [native_third,term_cut _ _ (by unfold locX;omega : 7+n*2 ≤ locX (n+1) m),point,
    R5Series.native _ (by rw [arm_size];omega) (tip (n+1)),
    term_cut _ _ (by omega : 7+n*2 ≤ 6+(n+1)*2),arm_cut]

theorem strict_pre (n m k : ℕ) : wt 4 (R5Series.board (arm n)) < wt 4 (R5Series.board (third (n+1) m (k+1))) := by
  rw [← third_pre n m (k+1)]
  exact wt_take (by omega) (by rw [third_size,Nat.succ_mul];unfold size;omega)

theorem third_lt (n m k : ℕ) : wt 4 (R5Series.board (third n m k)) < wt 4 (R5Series.board (point n m)) ∧
    wt 4 (R5Series.board (point n m)) < wt 4 (R5Series.board (arm n)) ∧ wt 4 (R5Series.board (arm n)) < rho (R5ZChain.branch 0 0) := by
  refine ⟨?_,?_,?_⟩
  · rw [native_third];exact lt_wt (term_step _ (width n m) le_rfl _)
  · rw [point,R5Series.native _ (by rw [arm_size];omega) (tip n)]
    exact lt_wt (term_step _ (by rw [arm_size];omega) (by omega) _)
  rw [← base_rank,arm,R5Series.native _ root.1 root.2];exact lt_wt (term_step _ root.1 (by decide) _)

theorem cofinal (m k : ℕ → ℕ) : (⨆ n, wt 4 (R5Series.board (third (n+1) (m n) (k n+1)))) = rho (R5ZChain.branch 0 0) := by
  apply le_antisymm
  · apply Ordinal.iSup_le;intro n
    obtain ⟨a,b,c⟩ := third_lt (n+1) (m n) (k n+1);exact (a.trans (b.trans c)).le
  rw [← arms_sup];apply Ordinal.iSup_le;intro n
  exact (strict_pre n (m n) (k n)).le.trans (Ordinal.le_iSup _ n)
end R5ZChainArms
