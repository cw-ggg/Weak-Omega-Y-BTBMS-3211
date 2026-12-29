import R5Translator

/-! 任意两个已经验证的部分互译程序可以合并，允许定义域重叠。 -/
namespace R5Translator
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
set_option autoImplicit false

structure Translation where
  toOrdinary : List ℕ → Option BTBMS.Forest
  toWeak : BTBMS.Forest → Option (List ℕ)
  inverse : ∀ s t, toOrdinary s = some t ↔ toWeak t = some s
  sound : ∀ {s t}, toOrdinary s = some t → EqualRank s t

namespace Translation
variable (f g : Translation) (s : List ℕ) (t : BTBMS.Forest)

theorem forward : prefer f.toOrdinary g.toOrdinary s = some t ↔
    f.toOrdinary s = some t ∨ g.toOrdinary s = some t :=
  prefer_iff fun _ p q => ((f.sound p).identify (g.sound q)).mp rfl

theorem backward : prefer f.toWeak g.toWeak t = some s ↔
    f.toWeak t = some s ∨ g.toWeak t = some s := by
  apply prefer_iff
  intro z p q
  exact ((f.sound ((f.inverse z t).mpr p)).identify (g.sound ((g.inverse s t).mpr q))).mpr rfl

def merge : Translation where
  toOrdinary := prefer f.toOrdinary g.toOrdinary
  toWeak := prefer f.toWeak g.toWeak
  inverse := by
    intro x y
    rw [forward,backward,f.inverse,g.inverse]
  sound h := ((forward f g _ _).mp h).elim f.sound g.sound

theorem merge_iff : (f.merge g).toOrdinary s = some t ↔
    f.toOrdinary s = some t ∨ g.toOrdinary s = some t := forward f g s t

theorem merge_symm_iff : (f.merge g).toWeak t = some s ↔
    f.toWeak t = some s ∨ g.toWeak t = some s := backward f g s t

theorem translated (h : f.toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ y : Cut, x.val.val = s ∧ y.val.val = t ∧ rho x = R y ∧
      ∀ i : Before ≃r below, i x = y ∧ i.symm y = x := by
  obtain ⟨x,y,a,b,r⟩ := f.sound h
  refine ⟨x,y,a,b,r,fun i => ⟨R5Series.image i r,?_⟩⟩
  rw [← R5Series.image i r,RelIso.symm_apply_apply]

end Translation

def base : Translation where
  toOrdinary := toOrdinary
  toWeak := toWeak
  inverse := inverse
  sound h := ((forward _ _).mp h).elim program_rank single_rank

end R5Translator
