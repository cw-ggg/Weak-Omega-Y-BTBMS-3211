import R5TranslatorMerge
import R5SeriesSixRun

/-! 同一个入口处理原有两族以及末添 6 的点和它的全部子项。 -/
namespace R5Translator
open R5Series.Six (y b)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
set_option autoImplicit false

def six : Translation where
  toOrdinary := R5Series.Six.toOrdinary
  toWeak := R5Series.Six.toWeak
  inverse := R5Series.Six.inverse
  sound := by
    intro s t h
    obtain ⟨k,a,rfl,rfl⟩ := (R5Series.Six.graph s t).mp h
    exact ⟨y k a,b k a,R5Series.Six.y_eq k a,R5Series.Six.b_eq k a,R5Series.Six.rank_pair k a⟩

def combined := base.merge six

theorem combined_iff (s : List ℕ) (t : BTBMS.Forest) : combined.toOrdinary s = some t ↔
    toOrdinary s = some t ∨ ∃ k a, s = R5Series.Six.weak k a ∧ t = R5Series.Six.ordinary k a := by
  rw [combined,Translation.merge_iff,← R5Series.Six.graph]
  rfl

theorem combined_inverse (s : List ℕ) (t : BTBMS.Forest) :
    combined.toOrdinary s = some t ↔ combined.toWeak t = some s := combined.inverse s t

theorem combined_six (K : ℕ) (a : Option ℕ) :
    combined.toOrdinary (y K a).val.val = some (b K a).val.val ∧
    combined.toWeak (b K a).val.val = some (y K a).val.val ∧ rho (y K a) = R (b K a) := by
  have p := R5Series.Six.pair K a
  exact ⟨(base.merge_iff six _ _).mpr (.inr p.1),
    (base.merge_symm_iff six _ _).mpr (.inr p.2.1),p.2.2⟩

theorem combined_translated {s : List ℕ} {t : BTBMS.Forest}
    (h : combined.toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ z : Cut, x.val.val = s ∧ z.val.val = t ∧ rho x = R z ∧
      ∀ i : Before ≃r below, i x = z ∧ i.symm z = x := combined.translated s t h

end R5Translator
