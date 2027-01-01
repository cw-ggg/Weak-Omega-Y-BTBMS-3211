import R5ZSelfRankUpper
import R5ZSelfRankBT
/-! 两个原生基本列、已校准的绝对上下界和严格共尾判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfRank
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open OmegaY.PTO (rho child)
open R5Z.Cantor.Queries.LiftRun.Tower (image floor image_inc)
open R5ZSelfReadY (original)
open R5ZSelfPassBT (B₀)
open R5ZYLiftPosition (weak)
open R5TriProbe (R)
open R5Translator (EqualRank)
noncomputable section

def above := parent.choose

theorem aboveWord : above.val.val = up := parent.choose_spec.1

theorem sourceOne : child above 1 = src := parent.choose_spec.2

theorem zero {s : GeneratedExpr} {x : ℕ} (e : s.val.val = stem ++ [x]) :
    (child s 0).val.val = stem := by
  have g : next s.val 0 = Dynamics.take s.val 8 := by
    apply code_injective;rw [zero_code,code_take,len,e];rfl
  change (next s.val 0).val = stem;rw [g];change s.val.val.take 8 = _;rw [e];rfl

theorem origin : (child src 0).val.val = stem ∧ child above 0 = child src 0 := by
  have e := zero (s:=src) (x:=51) left
  exact ⟨e,Subtype.ext (Subtype.ext ((zero aboveWord).trans e.symm))⟩

theorem nativeSeries : StrictMono (fun n => rho (child src n)) ∧
    (⨆ n, rho (child src n)) = rho src :=
  R5PointWeak.children (u:=[3,10,11,2,5,15,24]) (t:=51) left (by decide)

theorem aboveCuts (n : ℕ) : (rho (child above n) < rho src ↔ n = 0) ∧
    (rho (child above n) = rho src ↔ n = 1) ∧ (rho src < rho (child above n) ↔ 1 < n) := by
  have h := (R5PointWeak.children (s:=above) (u:=[3,10,11,2,5,15,24]) (t:=52) aboveWord (by decide)).1
  rw [←sourceOne,h.lt_iff_lt,h.injective.eq_iff,h.lt_iff_lt];omega

theorem heights : rho (weak 2) < rho (child src 0) ∧ rho (child src 0) < rho src ∧
    rho src < rho above ∧ rho above < rho (weak 3) := by
  refine ⟨?_,OmegaY.PTO.child_lt _ (by rw [left];decide) _,?_,?_⟩
  · rw [R5Global.less,origin.1];change R5ZYLiftPosition.b 2 < stem;rw [R5ZYLiftPosition.second.2];decide
  · exact sourceOne ▸ OmegaY.PTO.child_lt above (by rw [aboveWord];decide) 1
  obtain ⟨t,h,l⟩ := next_digit
  rw [R5Global.less,aboveWord];change up < R5ZYLiftPosition.b 3;rw [l]
  exact List.Lex.cons (.cons (.cons (.rel (show 11 < t by omega))))

theorem bounds :
    OneY.PairPTO.seedRank 3 < rho src ∧ rho src < OneY.PairPTO.seedRank 4 ∧
    OneY.PairPTO.seedRank 3 < R dst ∧ R dst < OneY.PairPTO.seedRank 63 ∧
    rho src < R (image 3) := by
  rw [←R5ZFullPairRank.Height.position 1,←R5ZFullPairRank.Height.position 2,
    ←R5ZFullPairRank.Height.position 61]
  exact ⟨bracketY.1,bracketY.2,(floor 2).trans_lt bracketB.1,
    bracketB.2.trans (R5HighIntegrate.upper 0 1),bracketY.2.trans_le (floor 3)⟩

theorem firstGap : ¬ EqualRank stem (array 0) := by
  rw [R5ZFullPairRank.eq_iff origin.1 (rows 0)]
  have z : R5PointAnchor.child dst 0 = image 0 := by
    apply Subtype.ext;apply Subtype.ext;rw [rows,R5Z.Cantor.Queries.LiftRun.Tower.image_word];rfl
  rw [z,←R5Z.Cantor.Queries.LiftRun.Tower.initial.1]
  exact ((R5ZYLiftPosition.increasing.2.2.1 (show 0 < 2 by decide)).trans heights.1).ne'

theorem compare : EqualRank original B₀ ↔
    (∀ n, ∃ j, rho (child src n) < R (R5PointAnchor.child dst j)) ∧
    (∀ n, ∃ j, R (R5PointAnchor.child dst n) < rho (child src j)) := by
  rw [equal,←nativeSeries.2,R5PointAnchor.rank_limit live]
  exact R5ZFullPairRank.test nativeSeries.1 (R5PointAnchor.increasing live)
end
end R5ZSelfRank
