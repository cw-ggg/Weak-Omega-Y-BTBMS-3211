import R5WReselectBodyMake
import R5WReselectBridge

set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open HeadClock R5WDescent R5WRegister R5WLogic R5WHistory R5WModelReview
open R5WFreeze R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D (R5WCrossJoin.query D Q) A₀) (d : X.PriceData)

local notation "S₀" => setup X d

local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))

/-- 在扩表重选的实际付价执行中，从同一份末切签发构造身体。 -/
theorem body : BodyGoal X d := by
  have cut := Safe.early d.archive.groups (grid M) d.price (Safe.clear_read R X.names) (R5WChart.bottom _ _)
  have selected := R5WReselectBody.selected ma (R5WKeys.localKey X.names X.read) cut run₀ X.priority
  intro a q keep issue
  exact R5WReselectBody.make ma ph run₀ X.src X.pool X.cmp X.cost (p' := X.p) rfl keep issue
    X.top X.read X.s X.value X.cert X.history X.old X.fall cut
    (fun x hx => (finish X d a q keep issue x hx).ge) X.chosen.2.1 selected

/-- 直接使用 `Local` 中选定的那一份价格。 -/
theorem pricedBody : BodyGoal X (Order.prices X).some := body X _

/-- 两个字段使用同一次执行，无需在不同价格表之间转移。 -/
theorem lastOfSend (send : Send X d) : Last X d := Last.mk send (body X d)

end
end R5WReselect.Paid
