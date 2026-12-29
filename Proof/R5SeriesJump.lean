import R5SeriesEntry
import R5TriAnchor

/-! 任意高位 A 及全部孩子的精确秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (child b rho)
open R5PointWeak (y z)
open R5PointWeak.Seam (entry)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {K : ℕ}

theorem z0 (K : ℕ) : z (K+2) 0 = b K := by simp [z]

theorem z_next (K n : ℕ) : z (K+2) (n+1) = b K * ω ^ z (K+2) n := by simp [z]

theorem local_value (l : 1 ≤ K) (n : ℕ) :
    wt 2 (term (begin_peak l) n) = z (K+2) n := by
  induction n with
  | zero => rw [term_zero,begin4 l,lifted l,z0]
  | succ n ih =>
    rw [wt_tower (begin_peak l) (by decide) (begin_low l) (begin_chain l) (begin_seam l) n,
      begin4 l,lifted l,ih,z_next]

theorem entry_child (l : 1 ≤ K) (n : ℕ) : rho (child (entry K) n) = z (K+2) (n+1) := by
  have w : Attached (beginAt K) 0 2 := by
    rw [begin_eq l]
    exact (y_attached l 2).take _
  rw [← core,native _ (begin_n l) (begin_peak l),wt_power (cross_zero _ _) (by decide : 0 < 2)
    (w.next (begin_peak l) le_rfl _),term_cut _ _ (by decide),begin2 l,local_value l,z_next]
  exact congrArg (fun u => u * ω ^ z (K+2) n) (core _)

theorem fixed (l : 1 ≤ K) : ω ^ b K = b K := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  exact R5PointWeak.seed_fixed k

theorem entry_rank (l : 1 ≤ K) : rho (entry K) = epsilonAbove (b K) := by
  rw [← R5PointWeak.Seam.entry_lub l]
  have v := R5TriAnchor.shifted (fixed l) _ (z0 K) (z_next K)
  refine Eq.trans ?_ (v.1.trans v.2)
  exact congrArg iSup (funext fun n => (entry_child l n).trans (z_next K n))

theorem a4_child (n : ℕ) : rho (child R5PointWeak.a4 n) = z 4 (n+1) :=
  entry_child (by decide : 1 ≤ 2) n

theorem a4_rank : rho R5PointWeak.a4 = epsilonAbove R5PointWeak.E :=
  entry_rank (by decide : 1 ≤ 2)
end
end R5Series
