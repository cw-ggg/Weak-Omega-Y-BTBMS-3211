import R5SeriesLadderRun

/-! 末 7 与普通 V (K+1) 1 及它们全体同下标子项的保秩互译。 -/
set_option autoImplicit false

namespace R5Series.Seven

theorem ranks : Ladder.Ranks 7 := ⟨by decide,seven_eq,seven_children⟩

end R5Series.Seven

def R5Translator.seven : R5Translator.Translation := R5Series.Ladder.translation R5Series.Seven.ranks

namespace R5Series.Seven
open Ladder (weak ordinary y b)

theorem pair (K : ℕ) (a : Option ℕ) :
    R5Translator.seven.toOrdinary (weak 7 K a) = some (ordinary 7 K a) ∧
    R5Translator.seven.toWeak (ordinary 7 K a) = some (weak 7 K a) ∧
    OmegaY.PTO.rho (y ranks K a) = R5TriProbe.R (b 7 K a) := by
  rw [← Ladder.y_eq ranks,← Ladder.b_eq]
  exact Ladder.pair ranks K a

theorem graph (s : List ℕ) (x : BTBMS.Forest) : R5Translator.seven.toOrdinary s = some x ↔
    ∃ K a, s = weak 7 K a ∧ x = ordinary 7 K a := Ladder.graph ranks s x

theorem inverse (s : List ℕ) (x : BTBMS.Forest) :
    R5Translator.seven.toOrdinary s = some x ↔ R5Translator.seven.toWeak x = some s :=
  R5Translator.seven.inverse s x

end R5Series.Seven
