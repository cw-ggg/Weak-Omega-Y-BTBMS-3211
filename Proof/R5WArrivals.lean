import R5WArrivalsBare
import R5WSample
import R5WSelection

/-! Original incoming bits on the actual paid cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WFreeze (Keys rank selected slots)
open R5WChart (grid Event)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V))
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {A₁ B C : Type} [LinearOrder A₁] [LinearOrder B] [LinearOrder C]
  {P : R5WKeys.Parts M.toHeadData A₁ B} {alpha : R5WPrices.Alphabet A₁ C}
  {decoder : R5WCode.Decoder n} {a : R5WPrices.Audit R decoder P alpha (selected R names ad k p h F adm)}
  (c : R5WPrices.Archive a L) (prices : ∀ i, Prices (L i))

local notation "S₀" => R5WFreeze.setup R names ad k p h F adm c.groups prices
local notation "Z₀" => c.groups.source prices
local notation "scan₀" => c.groups.scan (grid M) prices
local notation "S₁" => R5WSelection.setup R names ad k p h F adm c prices
local notation "g₀" => Classical.choose (execute M S₀)
local notation "cut₀" => R5WSelection.cut R decoder names P c.groups (grid M) prices
local notation "w₀" => R5WSelection.covers R names ad k p h F adm c prices
local notation "read₀" => R5WSelection.readable R names ad k p h F adm c prices
local notation "B₀" => R5WFreeze.bareSetup R names ad k p h F adm

variable (priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
  (keys : R5WKeys.Reads R P k)
include priority keys

theorem word_window (x) (lim : PriorLimits S₀ g₀ x) (a) (b : Old V) :
    Window b (R5WLimits.Incoming S₀ g₀ (R5WChart.paid Z₀ x false) (R5WChart.paid Z₀ x true) a) := by
  have run := (execute M S₀).choose_spec.1
  have q (t : Event Z₀) : Inputs M S₁ t :=
    inputs R (c := cut₀ t) (names' := names) (ad := ad) (p := p) rfl rfl
      (R5WKeys.localKey names keys) priority
      (R5WSelection.local_read R decoder names P c.groups (grid M) prices c.paid (fun _ => rfl) rfl t)
  rw [(w₀).incoming read₀ run (R5WChart.paid_pair _ _)]
  refine paidAt (T := S₁) ((w₀).run read₀ run) (R5WSelection.registered R names ad k p h F adm c prices).1
    (.ofDef (R5WFreeze.Safe.stock R names ad)) q x ?_ a b
  intro t l w ne many narrow u
  obtain ⟨s,m⟩ := lim t l w ne many narrow u
  exact ⟨s,fun y v => (m y v).trans (((w₀).actual read₀ t).mem y)⟩

theorem word (x) (lim : PriorLimits S₀ g₀ x) :
    R5WLimits.PairAt S₀ g₀ (R5WChart.paid Z₀ x false) (R5WChart.paid Z₀ x true) :=
  fun a _ b _ => word_window R names ad k p h F adm c prices priority keys x lim a b

/-- The same limit windows suffice for preselection, arrivals and the limit check. -/
theorem checks (windows : R5WSample.Windows S₀ g₀) : R5WLimits.Checks M S₀ g₀ := by
  have run := (execute M S₀).choose_spec.1
  have m := R5WFreeze.same R names ad k p h F adm c.groups prices
  have mid : SeenAt S₀ g₀ (R5WChart.middle _) := by
    refine through run (R5WChart.stamped _ _) (R5WFreeze.frozen m _)
      (.ofDef (R5WFreeze.Safe.stock R names ad)) _ ?_ ?_
    · intro u l
      exact inputs R (c := (scan₀).cut u) (names' := names) (ad := ad) (p := p) rfl rfl
        (R5WKeys.localKey names keys) priority
        (R5WFreeze.Safe.early c.groups (grid M) prices (R5WFreeze.Safe.clear_read R names) l)
    exact fun t _ ne many => windows t (R5WChart.limit_cases h t ne many) ne many
  have n₀ := R5WFreeze.middle_window R names ad k p h F adm c.groups prices mid
  have words := R5WFreeze.Safe.thresholds R decoder names P c.paid (fun _ => rfl)
  refine ⟨R5WFreeze.from_preliminary R names ad k p h F adm prices c priority keys n₀,
    early R names ad k p h F adm priority (R5WKeys.localKey names keys) c.groups prices,
    fun x => word R names ad k p h F adm c prices priority keys x ?_,
    R5WSample.full_of_windows R names ad k p h F adm c.groups prices words windows⟩
  exact fun t _ v => windows t (v.imp_right Or.inl)

theorem result (windows : R5WSample.Windows S₀ g₀) : R5WLimits.Result M S₀ g₀ := by
  refine R5WLimits.five (execute M S₀).choose_spec.1 scan₀ ?_
    (checks R names ad k p h F adm c prices priority keys windows)
  exact fun _ _ _ r _ eq => ⟨congrArg (R5WFreeze.label R M.toHeadData r) eq,congrArg (k.value r) eq⟩

theorem sampled (s : R5WSample.BareSteps B₀ (execute M B₀).choose)
    (later : R5WSample.Later S₀ g₀) : R5WLimits.Result M S₀ g₀ := by
  have words := R5WFreeze.Safe.thresholds R decoder names P c.paid (fun _ => rfl)
  exact result R names ad k p h F adm c prices priority keys
    (R5WSample.full R names ad k p h F adm c.groups prices words s later).1
end
end R5WArrivals
