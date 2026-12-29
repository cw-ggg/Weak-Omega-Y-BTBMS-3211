import R5SeriesJump
import R5SeriesOrd
import R5HighIntegrateTranslate

/-! 原序同构在整列高位入口和它们的每个孩子上取到的值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (b rho Before)
open R5PointWeak.Seam (entry)
open R5PointWeak (z)
open R5PointAnchor (child code)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5Series.Ord (Jk Mk)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section

theorem base_eq (K : ℕ) : R (node (K+1)) = b (K+2) := (R5HighIntegrate.seed K).2.1

theorem base_fix (K : ℕ) : ω ^ R (node (K+1)) = R (node (K+1)) := by
  rw [base_eq]; exact fixed (by omega)

theorem jump_value (K : ℕ) : R (Jk (K+1)) = epsilonAbove (b (K+2)) := by
  rw [R5PointAnchor.double_rank (Ord.codeJ _) (Ord.node_ready _) (base_fix K),base_eq]

theorem jump_eq (K : ℕ) : rho (entry (K+2)) = R (Jk (K+1)) := by
  rw [jump_value,entry_rank (by omega : 1 ≤ K+2)]

theorem J_zero (k : ℕ) : child (Jk k) 0 = node k :=
  R5PointAnchor.double_zero (Ord.codeJ _) (Ord.node_ready _)

theorem J_term (K n : ℕ) : R (child (Jk (K+1)) n) = z (K+4) n := by
  induction n with
  | zero => rw [J_zero,base_eq]; exact (z0 (K+2)).symm
  | succ n ih =>
    rw [R5PointAnchor.double_step (Ord.codeJ _) (Ord.node_ready _) n,ih,base_eq]
    exact (z_next (K+2) n).symm

theorem J_shift (K n : ℕ) : rho (OmegaY.PTO.child (entry (K+2)) n) =
    R (child (Jk (K+1)) (n+1)) := by
  rw [J_term,entry_child (by omega : 1 ≤ K+2)]

theorem J4 : rho R5PointWeak.a4 = R R5PointAnchor.J := by
  rw [← Ord.firstJ]; exact jump_eq 0

theorem J4_child (n : ℕ) : rho (OmegaY.PTO.child R5PointWeak.a4 n) =
    R (R5PointAnchor.term (n+1)) := by
  have t := J_shift 0 n
  rw [show 0+1=1 by rfl,Ord.firstJ] at t
  exact t

theorem J_band (K n : ℕ) : b (K+2) < R (child (Jk (K+1)) (n+1)) ∧
    R (child (Jk (K+1)) (n+1)) < R (Jk (K+1)) ∧ R (Jk (K+1)) < b (K+3) := by
  have h := R5PointWeak.Seam.strict (t:=1) (by omega : 1 ≤ K+2) ⟨le_rfl,by omega⟩
  rw [← J_shift,← jump_eq]
  refine ⟨h.1.trans_le (OmegaY.PTO.child_mono _ (Nat.zero_le _)),
    OmegaY.PTO.child_lt _ ?_ _,h.2.2.1.trans ((h.2.2.2.1.trans_lt h.2.2.2.2.1).trans h.2.2.2.2.2)⟩
  rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)]
  simp [R5PointWeak.A]

theorem image (f : Before ≃r R5WReselectReview.below) {x : GeneratedExpr} {y : Cut}
    (u : rho x = R y) : f x = y := by
  letI := R5WEqualityWindow.orderF
  apply typein_injective R5WReselectReview.below
  rw [← R5TriProbe.position,← R5TriProbe.position,R5HighIntegrate.rank,u]

theorem J_eval (f : Before ≃r R5WReselectReview.below) (K n : ℕ) :
    f (entry (K+2)) = Jk (K+1) ∧ f (OmegaY.PTO.child (entry (K+2)) n) =
      child (Jk (K+1)) (n+1) := ⟨image f (jump_eq K),image f (J_shift K n)⟩

end
end R5Series
