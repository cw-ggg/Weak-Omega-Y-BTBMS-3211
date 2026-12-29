import R5SeriesNine
import R5SeriesNineProgram

/-! 末 9 带附高的母项及两侧首代的无条件双向互译。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series

theorem Nine.ranks : Nine.Ranks := ⟨nine_eq,nine_children⟩

theorem nine_strict (K t : ℕ) : R5TriProbe.R (Ord.V (K+1) t) < OmegaY.PTO.rho (nine (K+1)) := by
  rw [nine_eq];exact R5PointAnchor.smaller (Ord.peakLive _).ne _

theorem nine_not_ladder : ¬ Ladder.Ranks 9 := fun h => (nine_strict 0 3).ne' (h.mother 0)

theorem firstPeak : Ord.peak 1 = R5PointAnchor.T := by
  letI := R5WEqualityWindow.orderF
  apply Ordinal.typein_injective R5WReselectReview.below
  rw [← R5TriProbe.position,← R5TriProbe.position,R5PointAnchor.rank_limit (Ord.peakLive _),
    R5PointAnchor.T_rank]
  exact congrArg iSup (funext fun n => congrArg R5TriProbe.R (Ord.Vone n))

theorem nine_first : OmegaY.PTO.rho (nine 1) = R5TriProbe.R R5PointAnchor.T :=
  (nine_eq 0).trans (congrArg R5TriProbe.R firstPeak)

end R5Series

def R5Translator.nine : R5Translator.Translation := R5Series.Nine.translation R5Series.Nine.ranks

namespace R5Series.NineRun
open R5Series.Nine (ranks weak ordinary y b Key fromY Match)

theorem pair (K : ℕ) (a : Key) :
    R5Translator.nine.toOrdinary (weak K a) = some (ordinary K a) ∧
    R5Translator.nine.toWeak (ordinary K a) = some (weak K a) ∧
    OmegaY.PTO.rho (y K a) = R5TriProbe.R (b K a) := by
  rw [← Nine.y_eq,← Nine.b_eq]
  exact Nine.pair ranks K a

theorem graph (s : List ℕ) (x : BTBMS.Forest) : R5Translator.nine.toOrdinary s = some x ↔
    ∃ K a, s = weak K a ∧ x = ordinary K a := Nine.graph ranks s x

theorem inverse (s : List ℕ) (x : BTBMS.Forest) :
    R5Translator.nine.toOrdinary s = some x ↔ R5Translator.nine.toWeak x = some s :=
  R5Translator.nine.inverse s x

theorem top (K : ℕ) : Match (nine (K+1)) (Ord.peak (K+1)) := Nine.top ranks K

theorem first_Y (K n : ℕ) : Match (OmegaY.PTO.child (nine (K+1)) n) (b K (fromY n)) :=
  Nine.first_Y ranks K n

theorem first_B (K n : ℕ) : Match (y K (.row n)) (R5PointAnchor.child (Ord.peak (K+1)) n) :=
  Nine.first_B ranks K n

end R5Series.NineRun
