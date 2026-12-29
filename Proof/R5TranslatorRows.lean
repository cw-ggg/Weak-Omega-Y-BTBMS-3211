import R5TranslatorSix
import R5SeriesSevenRun
import R5SeriesEightRun

/-! 在同一入口处理末添 7、8 的两类点及其全部同下标子项。 -/
namespace R5Translator
open R5Series.Ladder (weak ordinary)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
set_option autoImplicit false

def rows : Translation := combined.merge (seven.merge eight)

theorem rows_iff (s : List ℕ) (t : BTBMS.Forest) : rows.toOrdinary s = some t ↔
    combined.toOrdinary s = some t ∨
    (∃ K a, s = weak 7 K a ∧ t = ordinary 7 K a) ∨ (∃ K a, s = weak 8 K a ∧ t = ordinary 8 K a) := by
  rw [rows,Translation.merge_iff,Translation.merge_iff,R5Series.Seven.graph,R5Series.Eight.graph]

theorem rows_inverse (s : List ℕ) (t : BTBMS.Forest) :
    rows.toOrdinary s = some t ↔ rows.toWeak t = some s := rows.inverse s t

theorem rows_pair (t K : ℕ) (a : Option ℕ) (h : t = 7 ∨ t = 8) :
    rows.toOrdinary (weak t K a) = some (ordinary t K a) ∧
    rows.toWeak (ordinary t K a) = some (weak t K a) := by
  rw [← rows_inverse,and_self,rows_iff]
  rcases h with rfl|rfl
  · exact .inr (.inl ⟨_,_,rfl,rfl⟩)
  · exact .inr (.inr ⟨_,_,rfl,rfl⟩)

theorem rows_translated {s : List ℕ} {t : BTBMS.Forest} (h : rows.toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ z : Cut, x.val.val = s ∧ z.val.val = t ∧ rho x = R z ∧
      ∀ i : Before ≃r below, i x = z ∧ i.symm z = x := rows.translated s t h

end R5Translator
