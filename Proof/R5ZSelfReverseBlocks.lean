import R5ZSelfReverseExact
/-! 对同一张算术筛，三块模型中没有下降列，两块模型中确有下降列。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZSelfReverse
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYCover R5ZTowerChallenge
open R5TriProbe (R)
noncomputable section
variable {X : Type} {V : ℕ → X → X → Prop} {n : ℕ}

theorem impossible (M : Bare.Ground V) (g : Bare.Global M.toHeadData 3)
    (a : BareRun.Named M.toHeadData) : ¬ (screen n).Counter M := by
  letI := numOrder M.toHeadData
  rintro ⟨z,A,d,t,h,mix,col,p⟩
  have k (i) := ((pass n A _).mp (p i)).1
  exact (@Challenge.mk 1 0 X V M g a z A h mix d t col k).impossible

theorem three (n : ℕ) : Bare.proves (Bare.plus 3) (screen n).order :=
  (screen n).proves impossible

theorem threshold (n : ℕ) : OneY.PairPTO.seedRank 3 < (screen (n+1)).order.otp ∧
    (screen (n+1)).order.otp < OneY.PairPTO.seedRank 4 := by
  refine ⟨?_,Bare.global_strict (by decide : 0 < 3) (three _)⟩
  rw [exact_order];exact (old n).trans_lt (space _)

theorem not_two (n : ℕ) : ¬ Bare.proves (Bare.plus 2) (screen (n+1)).order :=
  fun h => (threshold n).1.not_gt (Bare.global_strict (by decide : 0 < 2) h)

theorem two (n : ℕ) : ∃ (X : Type) (V : ℕ → X → X → Prop) (M : Bare.Ground V),
    Bare.Global M.toHeadData 2 ∧ BareRun.Named M.toHeadData ∧ (screen (n+1)).Counter M := by
  by_contra h
  push Not at h
  exact not_two n ((screen _).proves (fun {X V} M => h X V M))
end
end R5ZSelfReverse
