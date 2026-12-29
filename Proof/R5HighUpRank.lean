import R5HighUpOrder
import R5HighUpCompiler

/-! 固定下标的上界及原始序型的合并。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open R5WEqualityWindow Ordinal
noncomputable section
variable {K n p : ℕ}

/-- 给定表数 m+6，弱端恰可取 2m+58。签名的参数槽数不进入宽度。 -/
theorem budget (m : ℕ) {Q : Declared.Order} {S : Signature K (m+6) p}
    (d : Refute (theory S) (target Q.full)) :
    Q.full.otp ≤ rho (child (root (K+2)) (2*m+58)) := by
  rw [show 2*m+58 = 2*(m+6+4)+38 by omega]
  exact program_bound d

/-- 在 m=n+1 时给出实际的严格号和下标，不要求补齐本身严格增秩。 -/
theorem upper_of_refute {S : Signature K (n+7) p}
    (d : Refute (theory S) (target (restricted (K+1) n).full)) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) := by
  rw [show 2*n+60 = 2*(n+1)+58 by omega]
  exact (strict_full (K+1) n).trans_le (budget (n+1) d)

theorem upper {S : Signature K (n+7) p} (h : InductionIn S (restricted (K+1) n)) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) :=
  upper_of_refute (refute h)

/-- 弱端用每个第一代的后继秩共尾，普通端用全标准前驱域上的共尾。 -/
theorem equality (k : ℕ)
    (lo : ∀ n, rho (child (root (k+1)) n) < R5TriProbe.R (R5TriProbe.child k n))
    (hi : ∀ n, R5TriProbe.R (R5TriProbe.child k n) < rho (child (root (k+1)) (2*n+60))) :
    R5TriProbe.R (R5TriProbe.node k) = b (k+1) := by
  refine le_antisymm ?_ ?_
  · rw [← R5TriProbe.limit_A]
    exact Ordinal.iSup_le fun n => ((hi n).trans (child_lt _ (Expansion.Dynamics.seed_nonempty _) _)).le
  apply (first_cofinal (root (k+1)) (Expansion.Dynamics.seed_nonempty _)).2
  rintro _ ⟨n,rfl⟩
  exact Order.succ_le_iff.mpr ((lo n).trans ((R5TriProbe.compare _ _).mpr
    (R5TriProbe.children k n).2))

/-- 两个严格初段的序型相等给出原关系同构，同时保留实际生成地址。 -/
theorem endpoint (K : ℕ)
    (lo : ∀ n, rho (child (root (K+2)) n) < R5TriProbe.R (R5TriProbe.child (K+1) n))
    (hi : ∀ n, R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    R5TriProbe.follow (BTBMS.seed 3) (R5TriProbe.address (K+1)) = some (R5TriProbe.L (K+1)) ∧
    R5TriProbe.R (R5TriProbe.node (K+1)) = b (K+2) ∧
    termRank K < b (K+2) ∧ b (K+2) < termRank (K+1) ∧
    Nonempty (pred (R5TriProbe.node (K+1)).val ≃r Subrel Before (fun y => Before y (root (K+2)))) := by
  have h := equality (K+1) lo hi
  have l : termRank K < R5TriProbe.R (R5TriProbe.node (K+1)) :=
    (R5TriProbe.bounds (k:=K+1) (Nat.succ_pos _)).1
  refine ⟨(R5TriProbe.generated _).1,h,l.trans_eq h,h.symm.trans_lt (R5TriProbe.upper_rank _),?_⟩
  letI := R5TriProbe.order (R5TriProbe.node (K+1))
  exact type_eq.mp (h.trans (type_subrel Before (root (K+2))).symm)

end
end R5HighUp
