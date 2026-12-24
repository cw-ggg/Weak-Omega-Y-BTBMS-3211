import R5WLinkPricesCheck
import R5WRenderLink
import R5WKeys

/-! 与整块读法共用同一个抬高程序、先序词和版本检查。 -/
set_option autoImplicit false
namespace R5WLinkPrices
open R5WInternal R5WCode R5WHistory OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat}

abbrev Rule (i t x : N) := i ≤ t → R5WRender.Raised R i t x (raisedAt R i t x)

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder (Num V)] [Zero (Num V)]
  (M : RawModel (Tests V)) {d : Num V → Num V}

theorem rules (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → R5WInternal.Earlier M (d j) (d i)) (ok : ∀ j, (R5WRender.shift n).check M (d j)) :
    ∀ i t x, Rule M i t x := by
  exact R5WRender.shifts (m := n) M names ad fall ok
end
end R5WLinkPrices
