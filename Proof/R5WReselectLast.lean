import R5WReselectChange
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "S₁" => full X d
local notation "read₀" => readable X d
local notation "w₀" => covers X d
local notation "H₀" => M.toHeadData
open R5WInternal R5WKeys R5WFreeze R5WBranches R5WModelReview
open Classical
local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)
local notation "T₀" => Setup.actual S₀ (view V g₀)
local notation "last₀" => R5WChart.last Z₀

/-- 末切保留的签发母项必已读至实长。 -/
theorem finish (b : O H₀) (q : Old V) (keep : (S₀).kept (view V g₀) b last₀)
    (issue : Issued H₀ b q) (x : Old V) (m : Mother H₀ q x) :
    (scan₀).cut last₀ x = R5WKeys.lengthAt R H₀ x := by
  have mem := R5WChanges.present run₀ (R5WChanges.enrolled run₀ keep ⟨q,issue,m⟩).1
  exact R5WChart.terminal_cut (rows R X.names) (slots R X.names)
    (R5WCrossStep.sheet R X.names X.ad X.k X.costOpen) X.pre.data X.costOpen X.names X.h X.F X.adm
    d.archive.groups d.price (S₀).data mem

/-- 只在本次付价执行末切仍保留的签发上要求剩余两项。 -/
structure Last : Prop where
  send : let S := S₀
    let g := g₀
    let last := last₀
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    let W := view V g
    let T := S.actual W
    ∀ a, S.kept W a last → ∀ u e, Adjacent u e → ∀ x, S.picked W u x →
      (T u).name x = ↑a → (∃ b, (T e).leastBad S.D b ∧ b ≤ (T e).name x) → (T e).name x < ↑a →
      ∃ z, S.picked W e z ∧ (T e).name z = (T e).name x ∧
        (T e).key x < (T e).key z ∧ (T e).size x < (T e).size z
  body : let S := S₀
    let g := g₀
    let last := last₀
    let Z := X.closed
    letI := numOrder H₀
    letI := numBot (H := H₀) S.h
    let T := S.actual (view V g)
    ∀ a r, S.kept (view V g) a last → Issued H₀ a r →
      Nonempty (R5WRead.Body S.D (T S.first) (T last) Z S.slots a (Mother H₀ r))

theorem resolve (v : Last X d) : False :=
  stop X d ⟨fun u e l b _ => change X d u e l b,fun b _ u e l => change X d u e l ↑b,v.send,v.body⟩
end
end R5WReselect.Paid
