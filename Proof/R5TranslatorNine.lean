import R5TranslatorRows
import R5SeriesNineRun

/-! 末添 9 的母项及两侧第一代和此前的双向程序共用一个入口。 -/
namespace R5Translator
open R5Series.Nine (Key weak ordinary fromY)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
set_option autoImplicit false

def peaks : Translation := rows.merge nine

theorem peaks_iff (s : List ℕ) (t : BTBMS.Forest) : peaks.toOrdinary s = some t ↔
    rows.toOrdinary s = some t ∨ (∃ K a, s = weak K a ∧ t = ordinary K a) := by
  rw [peaks,Translation.merge_iff,R5Series.NineRun.graph]

theorem peaks_inverse (s : List ℕ) (t : BTBMS.Forest) :
    peaks.toOrdinary s = some t ↔ peaks.toWeak t = some s := peaks.inverse s t

theorem peaks_pair (K : ℕ) (a : Key) :
    peaks.toOrdinary (weak K a) = some (ordinary K a) ∧
    peaks.toWeak (ordinary K a) = some (weak K a) := by
  rw [← peaks_inverse,and_self,peaks_iff]
  exact .inr ⟨_,_,rfl,rfl⟩

theorem peaks_translated {s : List ℕ} {t : BTBMS.Forest} (h : peaks.toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ z : Cut, x.val.val = s ∧ z.val.val = t ∧ rho x = R z ∧
      ∀ i : Before ≃r below, i x = z ∧ i.symm z = x := peaks.translated s t h

/-- 两个方向分别作用于两侧的真实基本列。 -/
theorem peaks_child (K n : ℕ) :
    peaks.toOrdinary (OmegaY.PTO.child (R5Series.nine (K+1)) n).val.val = some (ordinary K (fromY n)) ∧
    peaks.toWeak (R5PointAnchor.child (R5Series.Ord.peak (K+1)) n).val.val = some (weak K (.row n)) := by
  constructor
  · rw [← R5Series.Nine.b_eq,peaks_iff]
    exact .inr ((R5Series.NineRun.graph _ _).mp (R5Series.NineRun.first_Y K n).1)
  · rw [← R5Series.Nine.y_eq,← peaks_inverse,peaks_iff]
    exact .inr ((R5Series.NineRun.graph _ _).mp (R5Series.NineRun.first_B K n).1)

end R5Translator
