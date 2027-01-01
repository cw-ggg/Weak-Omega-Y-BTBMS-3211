import R5ZBareClock
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock.Examples
open Ordinal
open R5ZFullPairRank (dst y)
open R5ZHZYBare (A)
open OmegaY.PTO.Gap.Thin.Bare (proves plus)
attribute [local instance] R5ZBareClock.wo

theorem clock_value : (⨆ m, clock m) = Y := exact_clock
theorem script_value : PrimrecRel compare ∧ (letI := order; type compare = Y) := ⟨recursive,exact_order⟩
theorem fibre_below (m : ℕ) : (tree m).otp < OmegaY.PTO.rho (y false (2*m+3)) := by
  rw [tree_eq];exact narrow m
theorem checked_value : proves (plus 2) checked ∧ checked.otp = R5TriProbe.R (dst 0 false) :=
  ⟨single_proof.1,exact_screen⟩
theorem marker_value (n : ℕ) : typein lt (gate n) = R5TriProbe.R (A (n+1)) := cut_rank n
theorem fixed_three (b : ℕ → ℕ) : ∃ K, IsEmpty (Budget (gate 11) 3 b K) := (depth_gap 11 le_rfl).2 b
theorem branch_under (n m : ℕ) (p : Pass n m) : R5TriProbe.R (A (n+1)) < OmegaY.PTO.rho (y false (2*m+5)) :=
  (cost p).1.trans_lt ((cost p).2.1.trans (cost p).2.2)
theorem reverse_under (h : ∀ i, ∃ n m, i ≤ n ∧ Pass n m) : R5TriProbe.R (dst 0 false) = Y := equality h
end R5ZBareClock.Examples
