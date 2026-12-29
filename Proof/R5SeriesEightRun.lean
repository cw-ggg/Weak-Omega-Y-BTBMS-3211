import R5SeriesLadderRun
import R5SeriesEight

/-! 末 8 与普通 V (K+1) 2 及它们全体同下标子项的保秩互译。 -/
set_option autoImplicit false

namespace R5Series.Eight

theorem ranks : Ladder.Ranks 8 := ⟨by decide,eight_eq,eight_children⟩

end R5Series.Eight

def R5Translator.eight : R5Translator.Translation := R5Series.Ladder.translation R5Series.Eight.ranks

namespace R5Series.Eight
open Ladder (weak ordinary y b)

theorem pair (K : ℕ) (a : Option ℕ) :
    R5Translator.eight.toOrdinary (weak 8 K a) = some (ordinary 8 K a) ∧
    R5Translator.eight.toWeak (ordinary 8 K a) = some (weak 8 K a) ∧
    OmegaY.PTO.rho (y ranks K a) = R5TriProbe.R (b 8 K a) := by
  rw [← Ladder.y_eq ranks,← Ladder.b_eq]
  exact Ladder.pair ranks K a

theorem graph (s : List ℕ) (x : BTBMS.Forest) : R5Translator.eight.toOrdinary s = some x ↔
    ∃ K a, s = weak 8 K a ∧ x = ordinary 8 K a := Ladder.graph ranks s x

theorem inverse (s : List ℕ) (x : BTBMS.Forest) :
    R5Translator.eight.toOrdinary s = some x ↔ R5Translator.eight.toWeak x = some s :=
  R5Translator.eight.inverse s x

end R5Series.Eight
