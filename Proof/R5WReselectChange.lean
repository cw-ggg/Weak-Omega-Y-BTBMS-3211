import R5WReselectPanel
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
theorem shared : Common X.pre (S₀) := R5WChart.shared d.archive.groups d.price (slots R X.names)
    (R5WCrossStep.sheet R X.names X.ad X.k X.costOpen) X.pre.data (S₀).data X.costOpen X.names X.h X.F X.adm

theorem complete {e : Event Z₀} {x : Old V} (l : middle Z₀ < e) (live : (T₀ e).member x) :
    X.rows.len x = lengthAt R H₀ x :=
  full_after (R5WFreeze.rows R X.names) (shared X d) (execute M X.pre).choose_spec.1 run₀ l live

theorem boundary {e : Event Z₀} {x : Old V} (live : (T₀ e).member x)
    (lt : X.rows.len x < lengthAt R H₀ x) : e ≤ middle _ ∧ X.rows.len x = clear R X.names x := by
  refine ⟨le_of_not_gt (fun l => lt.ne (complete X d l live)),?_⟩
  change (if pickedAt X.pre (execute M X.pre).choose x then lengthAt R H₀ x else clear R X.names x) = _
  split
  · next h => exact (lt.ne (if_pos h)).elim
  rfl

def prices (e : Event Z₀) : R5WChanges.Prices (panel X d) e := by
  have zero := R5WPrices.zero_at X.sound X.top X.names X.b X.trim
  refine d.archive.paid.prices d.price _ e (D := D) (f := X.P.height)
    (fun x l => (read X d l.2).short (bound X x)) ?_ (fun _ _ _ _ s => R5WKeys.second R X.P.height s) ?_ (fun _ => rfl)
  · intro x l i g
    have w := (stop_at R X.names x).choose_spec.2 _ ((R5WKeys.num_order X.names _ _ R.less).mpr g)
    exact (zero x i).1 w.2
  intro x l q b
  change R5WKeys.cell R H₀ X.P.height x (X.rows.len x) = ↑q at b
  have t := (R5WKeys.live R X.P.height x (X.rows.len x) (H := H₀)).mp (b.symm ▸ WithBot.coe_ne_bot)
  obtain ⟨m,e⟩ := boundary X d l.1 t
  refine ⟨m,?_⟩
  rw [R5WKeys.second R X.P.height b]
  apply (zero _ _).2
  rw [e] at t ⊢
  exact fun u => (stop_at R X.names x).choose_spec.1 ⟨t,u⟩

theorem change (u e : Event Z₀) (adj : Adjacent u e) (b : Label H₀) : Change (T₀ u) (T₀ e) b := by
  have sub (x) (live : (T₀ e).member x) : (retained X d e).member x :=
    ⟨live,((S₀).inter run₀ e ⟨⟨_,adj.1⟩⟩ _).mp live _ (((S₀).bottom u).trans_lt adj.1)⟩
  have law := (panel X d).motion adj (fun _ m =>
    ⟨R5WChanges.present run₀ (((S₀).inter run₀ e ⟨⟨_,adj.1⟩⟩ _).mp m.1 _ adj.1),m.2⟩) (prices X d e) b
  exact ⟨fun x m => law.weak x (sub _ m),fun x y m t => law.strict x y (sub _ m) (sub _ t),
    fun x y m t => law.first x y (sub _ m) (sub _ t)⟩
end
end R5WReselect.Paid
