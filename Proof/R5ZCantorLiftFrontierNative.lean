import R5ZCantorLiftFrontierTests
/-! Application of the paired-frontier argument to the two native orders. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success Port forward backward)
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
open R5ZOuterFuel.Native (runY runBT)
variable {P : Machine Word Forest} {Q : Machine Forest Word}

abbrev Progress (P : Machine Word Forest) (Q : Machine Forest Word) :=
  Steps yRun bRun yFace bFace P Q

theorem correct (h : Progress P Q) : Tests P Q := by
  have t := h.tests Codec.words_ok Codec.forests_ok wellY wellB
  have a := laws t
  have b := core_limit weak_finite (P:=P) (D:=bRun) a.weak
  refine ⟨stable_of_core b,stable_of_core (core_limit ordinary_finite (P:=Q) (D:=yRun) a.ordinary),?_⟩
  intro x i j n y e
  exact success.mp (t.back x (level_zero.mpr ⟨i,j⟩) y (success.mpr ⟨n,e⟩))

theorem equivalent (a : R5ZTipDescent.Initial yRun yFace P)
    (b : R5ZTipDescent.Initial bRun bFace Q) : Progress P Q ↔ Tests P Q := by
  refine ⟨correct,?_⟩
  rintro ⟨h,k,r⟩
  refine (steps_iff R5ZTipDepth.liftY R5ZTipDepth.liftB R5ZTipDescent.weak R5ZTipDescent.ordinary
    R5ZTipDepth.crownY R5ZTipDepth.crownB a b Codec.words_ok Codec.forests_ok wellY wellB).mpr ?_
  exact ⟨h.segment Codec.words_ok Codec.forests_ok,k.segment Codec.forests_ok Codec.words_ok,r.returns⟩

variable {p : Port Word} {q : Port Forest}

theorem native (h : Progress (forward p q) (backward q p)) (x : Word) (t : Forest) :
    ((∃ n, runY p q n x = some t) ↔ EqualRank x t) ∧
    ((∃ n, runBT p q n t = some x) ↔ EqualRank x t) ∧
    ((∃ n, ∀ m ≥ n, runY p q m x = some t ∧ runBT p q m t = some x) ↔ EqualRank x t) :=
  Execution.graph (correct h) x t
end R5Z.Cantor.Queries.LiftRun.Frontier
