import R5WReselect

set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open HeadClock R5WDescent R5WRegister R5WLogic R5WHistory R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "H₀" => M.toHeadData
local notation "last₀" => R5WChart.last Z₀

abbrev BodyGoal : Prop :=
    let S := S₀
    let g := g₀
    let last := last₀
    let Z := X.closed
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    let T := S.actual (view V g)
    ∀ a r, S.kept (view V g) a last → Issued H₀ a r →
      Nonempty (R5WRead.Body S.D (T S.first) (T last) Z S.slots a (Mother H₀ r))
end
end R5WReselect.Paid
