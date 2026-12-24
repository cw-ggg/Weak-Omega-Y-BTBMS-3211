import R5WLinkPricesShift

/-! 仅在实际用到的真标上解释共同原点的键。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLinkPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WFreeze R5WLogic Classical
open R5WInternal R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder B]
  {x y : Old V} {v w i j t : Num V}

abbrev origin (H : HeadData V) (x : Old V) := phys R (address R H x)

def Support (H : HeadData V) (x : Old V) := ∀ p < lengthAt R H x,
  R5WRender.Valid R H x (R5WPrices.val R (R5WPrices.col R H x) p)

variable {R}

theorem support_of_layout (laws : R5WRender.Laws R D) (ok : Sound R D) {z : Num V} {f : Old V}
    (load : Load R H x z f) (vld : R5WRender.Valid R H x v)
    (layout : ∀ j, R5WRender.Layout R z (start R z) j v) : Support R H x := by
  intro p l
  rw [lengthAt,address_eq R load] at l
  rw [R5WPrices.col,address_eq R load]
  by_cases h : start R z ≤ p
  · obtain ⟨j,rfl⟩ := R5WBlocks.shift_onto R _ _ h
    obtain ⟨pos,b,e,_⟩ := layout j
    have m := b.mpr l
    have g := (R5WRender.nested laws vld pos m).2
    rw [e m] at g
    exact g
  rw [R5WFreeze.start] at h
  split at h
  · rename_i empty
    have q := le_antisymm ((R5WBlocks.lt_next R).mp (lt_of_not_ge h)) (R5WBlocks.zero_le R p)
    rw [R5WPrices.val,q,empty]
    intro j t
    rw [(ok R.zero R.zero).2.2.2.1.mp rfl] at t
    exact ((R5WBlocks.zero_le R _).not_gt t).elim
  exact (h (R5WBlocks.zero_le R _)).elim
end
end R5WLinkPrices
