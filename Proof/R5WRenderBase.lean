import R5WChangesActual
import R5WKeysJoint
set_option autoImplicit false
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WChanges
open R5WHistory (Listed Attached)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] [LinearOrder K] {n : Nat}
  {P : R5WChart.Source H n X} {D : Five H (n+2)}

def Cursors (R : RawModel (Tests V)) (B : R5WChart.Scan P D)
    (T : R5WChart.Event P → Fibre H K (O H)) (d : Num V → Num V) :=
  ∀ e x, (T e).member x → ∀ z f, Load R H x z f → ∀ j s,
    Listed R (d j) (R5WBranches.base R z) s → Attached R s (R5WBranches.base R z) (word R z) s →
    ∀ k, k < len R (head R z) → B.due x k = e → B.cut e x = R.S k →
    ∀ i y, i < phys R z → Record R H x z i y → (T e).member y →
    ∀ r, B.spent e y r ↔ r < count R s (phys R z) k i
end R5WRender
