import R5ZSelfPeak
set_option autoImplicit false
namespace R5ZSelfPeak.Check
open OmegaY.PTO (rho)
open R5TriProbe (R)
open R5ZSelfRank (src dst marker)
open R5ZSelfWindow (part read Run line)

example : rho src ≤ R dst := upper
example : rho (part 0) ≤ rho (read 4) := part_le 0
example : [1,4,2,5,15,24,50] < (read 5).val.val := by
  have h := (R5Global.less _ _).mp (markerCovered 0 5 le_rfl)
  rw [R5ZSelfWindow.partZero] at h;exact h
example : Run (read 4) 0 ↔ (read 4).val.val < marker := run 0 4 le_rfl
example (k : ℕ) (h : ¬Run (read (k+4)) k) : rho src < R dst := separation.mpr ⟨k,h⟩
example (k : ℕ) : OneY.Normalization.rank (row (k+1)) < R (line (k+5)) := row_lt (k+1)
example : R5Translator.EqualRank [1,3,10,11,2,5,15,24,51] R5ZSelfPassBT.B₀ ↔ R dst ≤ rho src := remaining
end R5ZSelfPeak.Check
