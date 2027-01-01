import R5ZSelfReverse
set_option autoImplicit false
namespace R5ZSelfReverse.Check
open R5ZSelfRank (src dst Local)
open R5ZSelfPeak (row strong)
open R5ZSelfWindow (Run read)
open R5ZHZYCover (Screen)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OmegaY.PTO.Gap.Thin

example (k : ℕ) : OneY.Normalization.rank (row k) < R (gate (k+3)) := thin k
example (k : ℕ) : (screen k).order.otp = R (gate k) := exact_order k
example : Bare.proves (Bare.plus 3) (screen 4).order := three 4
example : ¬ Bare.proves (Bare.plus 2) (screen 4).order := not_two 3
example : ¬ Routes 4 (row 1) := blocked 1
example {m : ℕ} {F : Fin m → Screen} (h : Covers 4 F) :
    ∃ i, FailsTwo (part 4 (F i)) ∧ ∀ j ≤ 1, ¬ Piece 4 (F i) (row j) := barrier h
example : Entire 0 ↔ Routes 4 strong := interior
example {s} (l : Local (gate 4) s) : Run s 0 ↔ Patches 4 := peak l
example (k : ℕ) (h : ¬ Patches (k+4)) : ¬ Run (read (k+4)) k ∧ rho src < R dst :=
  ⟨miss h,failure.mpr ⟨k,h⟩⟩
example : R dst ≤ rho src ↔ ∀ k, Patches (k+4) := reverse
example : R5Translator.EqualRank [1,3,10,11,2,5,15,24,51] R5ZSelfPassBT.B₀ ↔ ∀ k, Patches (k+4) := equality
end R5ZSelfReverse.Check
