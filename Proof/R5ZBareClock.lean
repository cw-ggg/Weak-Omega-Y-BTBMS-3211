import R5ZBareClockCompact
/-! 固定实际支的充分条件。首宽不能统一，有限检验需要逐码统一限额。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open R5ZFullPairRank (dst y)
open R5ZHZYBare (A)
noncomputable section
attribute [local instance] wo

def Pass (n m : ℕ) := ∃ b, ∀ K, Nonempty (Budget (gate n) m b K)

theorem cost {n m : ℕ} (h : Pass n m) :
    R5TriProbe.R (A (n+1)) ≤ clock (m+1) ∧ clock (m+1) < (tree (m+1)).otp ∧
    (tree (m+1)).otp < OmegaY.PTO.rho (y false (2*m+5)) := by
  obtain ⟨T⟩ := exact_test.mpr h
  rw [←cut_rank,tree_eq,show 2*m+5 = 2*(m+1)+3 by omega]
  exact ⟨T.cost,(limits _).1,narrow _⟩

theorem required {n m : ℕ} (h : Pass n m) : n < 2*m+5 :=
  R5ZHZYBare.necessary ((cost h).1.trans ((cost h).2.1.trans (cost h).2.2).le)

theorem obstruction {n m : ℕ} (l : 2*m+5 ≤ n) (b : ℕ → ℕ) :
    ∃ K, IsEmpty (Budget (gate n) m b K) := by
  by_contra! h
  exact l.not_gt (required (show Pass n m from ⟨b,h⟩))

theorem depth_gap (n : ℕ) (h : 11 ≤ n) :
    (∀ K, Nonempty (Budget (gate n) 3 (fun _ => K+3) K)) ∧
    ∀ b, ∃ K, IsEmpty (Budget (gate n) 3 b K) :=
  ⟨finite_test _,obstruction h⟩

theorem gate_mono : StrictMono (fun n => typein lt (gate n)) := by
  intro n m h
  simp only [cut_rank]
  exact R5ZFullPairRank.sample_inc 0 false id h

theorem reverse (h : ∀ i, ∃ n m, i ≤ n ∧ Pass n m) : R5TriProbe.R (dst 0 false) ≤ Y := by
  rw [←exact_screen,←gate_limit]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,m,l,p⟩ := h i
  have u : typein lt (gate n) ≤ clock (m+1) := by rw [cut_rank];exact (cost p).1
  exact (gate_mono.monotone l).trans (u.trans (clock_lt _).le)

theorem equality (h : ∀ i, ∃ n m, i ≤ n ∧ Pass n m) : R5TriProbe.R (dst 0 false) = Y :=
  le_antisymm (reverse h) (R5ZHZYMountain.Joint.pair false)

theorem failure (h : Y < R5TriProbe.R (dst 0 false)) :
    ∃ i, ∀ n ≥ i, ∀ m b, ∃ K, IsEmpty (Budget (gate n) m b K) := by
  by_contra! a
  exact h.not_ge (reverse fun i => by
    obtain ⟨n,l,m,b,t⟩ := a i
    exact ⟨n,m,l,b,t⟩)
end
end R5ZBareClock
