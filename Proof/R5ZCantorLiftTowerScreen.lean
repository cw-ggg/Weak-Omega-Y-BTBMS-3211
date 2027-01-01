import R5ZCantorLiftTowerRank
import R5ZHZYScrScreen
/-! On the reverse side, a strict error would produce a countermodel for
    every sufficiently late physical branch and for every choice of screen. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open OmegaY.PTO.Gap Thin
open R5ZHZYCover (Screen branch)
open R5ZFullPairRank (dst target)
open R5ZYLiftPosition (b)
open R5Translator (EqualRank)
open OneY.PairPTO (seedRank)
open R5TriProbe (R)
open R5ZHZYScr (screen)
variable {k : ℕ}

theorem supplied (h : ∀ i, ∃ j ≥ i, (screen (k+1) j).Supply (k+2)) :
    EqualRank (b (k+2)) (target k true) := by
  apply (cofinal_test k).mpr
  intro i
  obtain ⟨j,l,g⟩ := h i
  exact ⟨j,l,R5ZHZYCover.cover (R5ZHZYScr.data g)⟩

theorem failure : ¬ EqualRank (b (k+2)) (target k true) ↔
    ∃ i, ∀ j ≥ i, seedRank (k+3) ≤ R (branch k j) := by
  rw [cofinal_test]
  simp only [R5ZFullPairRank.Height.covered,not_forall,not_exists,not_and,not_lt]

open scoped R5WCode

theorem countermodels (h : ¬ EqualRank (b (k+2)) (target k true)) :
    ∃ i, ∀ j ≥ i, ∀ F : Screen, (∀ x : R5ZHZYCover.Earlier k j,
      F.keep (Encodable.encode (R4Validity.enc x.val.val))) →
      ∃ (X : Type) (W : ℕ → X → X → Prop) (M : Bare.Ground W),
        Bare.Global M.toHeadData (k+2) ∧ BareRun.Named M.toHeadData ∧ F.Counter M := by
  obtain ⟨i,e⟩ := failure.mp h
  refine ⟨i,?_⟩
  intro j l F t
  by_contra no
  push Not at no
  have p := F.proves (n:=k+2) (fun {X W} M => no X W M)
  have v : R5ZFullPairRank.Height.Covered (k+1) (branch k j) :=
    ⟨F.order,p,⟨F.embedding t⟩⟩
  exact (e j l).not_gt ((R5ZFullPairRank.Height.covered _ _).mp v)
end R5Z.Cantor.Queries.LiftRun.Tower
