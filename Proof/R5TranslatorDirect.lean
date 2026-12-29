import R5TranslatorOrbit
import R5SeriesFigureFast

/-! 双头路径优先走差分公式。其余输入沿用已证的各族译法。 -/
set_option autoImplicit false
namespace R5Translator
open R5Series.Figure (Data Domain Reach twos twos_path width)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)

def direct : Translation := figuresFast.merge peaks

theorem direct_iff (s : List ℕ) (x : BTBMS.Forest) : direct.toOrdinary s = some x ↔
    Domain (s,x) ∨ peaks.toOrdinary s = some x := by
  rw [direct,Translation.merge_iff,R5Series.Figure.Fast.full_graph]

theorem direct_inverse (s : List ℕ) (x : BTBMS.Forest) :
    direct.toOrdinary s = some x ↔ direct.toWeak x = some s := direct.inverse s x

theorem direct_eq : direct = orbit := by
  have f : direct.toOrdinary = orbit.toOrdinary := by
    funext s;apply Option.ext
    intro x
    exact (direct_iff s x).trans (or_comm.trans (orbit_iff s x).symm)
  have b : direct.toWeak = orbit.toWeak := by
    funext x;apply Option.ext
    intro s
    rw [← direct_inverse,← orbit_inverse,f]
  exact (show ∀ p q : Translation, p.toOrdinary = q.toOrdinary → p.toWeak = q.toWeak → p = q by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl; rfl) _ _ f b

theorem direct_translated {s : List ℕ} {x : BTBMS.Forest} (h : direct.toOrdinary s = some x) :
    ∃ y : GeneratedExpr, ∃ z : Cut, y.val.val = s ∧ z.val.val = x ∧ rho y = R z ∧
      ∀ i : Before ≃r below, i y = z ∧ i.symm z = y := direct.translated s x h

theorem direct_pair {p : Data} (d : Domain p) :
    direct.toOrdinary p.1 = some p.2 ∧ direct.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  have h := (direct_iff p.1 p.2).mpr (.inl d)
  exact ⟨h,(direct_inverse _ _).mp h,direct.sound h⟩

/-- 每个层号、任意有限深度，都存在逐次严格增宽的同步展开。 -/
theorem depth (K n : ℕ) : ∀ k, k ≤ n →
    let p := twos K n k
    let q := twos K n (k+1)
    OmegaY.Expansion.expand p.1 2 = .ok q.1 ∧ BTBMS.expand p.2 2 = some q.2 ∧ width p < width q ∧
    direct.toOrdinary p.1 = some p.2 ∧ direct.toWeak q.2 = some q.1 ∧ EqualRank q.1 q.2 := by
  intro k l
  obtain ⟨a,_,_,b,c,d,e⟩ := twos_path K n k l
  exact ⟨b,c,e,(direct_pair (.inl ⟨_,a⟩)).1,(direct_pair (.inl ⟨_,d⟩)).2⟩

end R5Translator
