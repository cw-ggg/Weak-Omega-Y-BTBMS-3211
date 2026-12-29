import R5HighBlank
import R5HighPoint

/-! 以同一物理表解释纯空前段和正高报价。 -/
set_option autoImplicit false
namespace R5HighBlank
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open R5HighAux.Old R5HighEvents R5HighUp R5HighPoint
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)

theorem point_eval (T : Obj B → Oracle K (n+6) B) {cost : Active.Registry K n}
    (st : Stored B T) (read : Active.Reads (f.book T) cost z) :
    PointAt (point (blank K) cost) (f.book T).history z (cut f T) :=
  R5HighPoint.point_eval f T st (clear f) (low f) read

end
end R5HighBlank
