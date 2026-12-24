import R5WSlotsReviewOrder
import R5WLate
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WSlotsReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin R5WLetterMin
open R5WGoodPart (Used NoLetters)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1))
local notation "H₀" => M.toHeadData

/-- 只迁移实际字母列。两个读码公式在同一物理点取值。 -/
theorem recode (a b : Letters X.P X.trim.alpha) (v : Num V → X.C)
    (used : ∀ j, Used X.audit i (v j)) (ad : Admissible H₀ (a.code ∘ v)) :
    Admissible H₀ (b.code ∘ v) := by
  obtain ⟨g,_,read⟩ := ad
  let P := fun x y => ∃ z : Point V, ∃ w, Graph.Entry (part V) g x w ∧
    a.code (letter X i z) = w ∧ b.code (letter X i z) = y
  have low : Binary (W := part V) P := by
    refine binary (H := H₀) (existsPoint ?_)
    intro Y Δ π m r t j l
    refine Safe.exOld H₀ ?_
    intro Z Θ ρ u w h
    have p : Term H₀ {old} (old (V := V)) := .inl rfl
    have d := Eval.number H₀ (a := j ∘ ρ) (u.term l)
    exact (Safe.entry_old_def (z := fun _ => g) (x := Prod.fst ∘ π ∘ ρ) (y := w)
      (.const _ (.old g.property)) (u.term (m.term (p.fst _))) h).and
      ((a.read (n-i.val) (r := r ∘ ρ) (y := w) (u.term t) d h).and
        (b.read (n-i.val) (r := r ∘ ρ) (y := Prod.snd ∘ π ∘ ρ) (u.term t) d
          (u.term (m.term (Term.snd H₀ _ _)))))
  have eq (j y) : P (OldInduction.old H₀ j) y ↔ y = b.code (v j) := by
    constructor
    · rintro ⟨z,w,m,e,rfl⟩
      exact congrArg b.code (a.inj (e.trans ((read j w).mp m).symm))
    rintro rfl
    obtain ⟨z,k,_,_,e⟩ := origin X i (used j)
    exact ⟨(z.val.1,k),_,(read j _).mpr rfl,congrArg a.code e,congrArg b.code e⟩
  obtain ⟨f,r,s⟩ := R5WPrices.graph M.toHeadData.model (NatPlus.wObj H₀) low (by
    intro x m
    obtain ⟨j,rfl⟩ := NatPlus.numbers H₀ x m
    exact ⟨_,eq j⟩)
  exact ⟨f,r,fun j y => (s _ _).trans ((and_iff_right (NatPlus.mem H₀ j)).trans
    ((eq j y).trans eq_comm))⟩

abbrev withCode (b : Letters X.P X.trim.alpha) : Request M R D Q A₀ := { X with letters := b }

theorem least_recode (b : Letters X.P X.trim.alpha) : (withCode X b).Least i ↔ X.Least i := by
  rw [least_iff,least_iff]
  constructor
  · exact fun stop v ad l p => stop v (recode X i X.letters b v p ad) l p
  exact fun stop v ad l p => stop v (recode X i b X.letters v p ad) l p

/-- 逐槽可独立换码，亦可独立给出分解。两种自由度都不改变原码极小性。 -/
theorem choices : (∃ b, (withCode X b).Least i ∨ (withCode X b).Decomposition i) ↔ X.Least i := by
  constructor
  · rintro ⟨b,h⟩
    exact (least_recode X i b).mp (slot_least _ i h)
  exact fun h => ⟨X.letters,.inl h⟩

variable (Y : Request M R D (R5WSmallLetters.checks n Q) A₀)

theorem remaining : R5WLate.Remaining Y ↔ ∀ j, Y.Least j := by
  constructor
  · rintro ⟨b,h⟩ j
    exact (choices Y j).mp ⟨b,h j⟩
  exact fun h => ⟨Y.letters,fun j => .inl (h j)⟩

theorem same_run (b : Letters Y.P Y.trim.alpha) (s : ∀ j, Y.Least j) :
    let Z := withCode Y b
    Z.Early ∧ (∀ j, R5WGoodPart.SmallLetters Z.audit b j) ∧
    ∃ d : Z.PriceData, d.archive.letters = b ∧ Z.Late d ∧ Z.Windows d.archive d.price ∧
      (R5WRegister.execute M (R5WSelection.setup R Z.names Z.ad Z.k Z.p Z.h Z.F Z.adm
        d.archive d.price)).choose = (R5WRegister.execute M (R5WFreeze.setup R Z.names Z.ad Z.k
          Z.p Z.h Z.F Z.adm d.archive.groups d.price)).choose := by
  intro Z
  have e := R5WEarly.early Z
  let f := R5WSmallLetters.first Z e (fun j => .inl ((least_recode Y j b).mpr (s j)))
  let d := (Z.priced f).some
  have l : Z.Late d := R5WLate.chosen Z f
  exact ⟨e,R5WSmallLetters.bound Z b,d,d.code,l,
    (R5WWindows.joint R Z.names Z.ad Z.k Z.p Z.h Z.F Z.adm d.archive d.price
      Z.priority Z.read e l).2.1,
    R5WSelection.same_execute R Z.names Z.ad Z.k Z.p Z.h Z.F Z.adm d.archive d.price⟩
end
end R5WSlotsReview
