import R5WGoodPartBare
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C K L : Type} {V : ℕ → U → U → Prop}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
variable {u : Num V → Old V} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J₀ : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J₀.admissible = Admissible M.toHeadData)

local notation "S₀" => bareSetup R names ad k p h J₀ adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => R5WFreeze.selected R names ad k p h J₀ adm
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

variable {D : R5WCode.Decoder n} {P : R5WKeys.Parts M.toHeadData A B}
  {F : Alphabet A C} {f : Num V → Num V} {key : Old V → L} {cost : Ranking M.toHeadData}
  {Y : Rows M.toHeadData} (au : R5WPrices.Audit R D P F Y) (b : Letters P F)

local notation "T₀" => R5WBlocks.pool R f M.toHeadData key cost

def LocalBlocks (f : Num V → Num V) (key : Old V → L) (cost : Ranking M.toHeadData) :=
  ∀ e : Fin (n+1), ∃ W : Blocks M.toHeadData Z₀ (R5WBlocks.pool R f M.toHeadData key cost) (Used au e) b.code,
    Payments W (Set.range u) picked₀

theorem run_on (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))
    (active : ActiveTest Y)
    (best : let T := T₀; letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
      Best T J₀ cost.rank () u)
    (blocks : LocalBlocks R names ad k p h J₀ adm au b f key cost) : Priced au b := by
  have keys := R5WKeys.localKey names read
  have ph := preliminary R names ad k p h J₀ adm prio keys
  have q := optimal S₀ (execute M S₀).choose_spec.1 ph (R5WFreeze.rank R names p).sizeFirst
  refine archive au b h active ?_ ?_
  · intro i
    obtain ⟨W,w⟩ := blocks i
    exact W.bound w names (raw_bound R names ad k p h J₀ adm f key cost)
  intro i v old dec live
  obtain ⟨W,w⟩ := blocks i
  refine W.stop w names h b.inj old live J₀ adm ?_ q (fun {_ _} l => dec _ _ l)
  rintro _ ⟨j,rfl⟩
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  exact best.selected cost.sizeFirst j

variable {d : R5WKeys.TextOrder R M.toHeadData A} (s : Sound R D) (c : R5WKeys.Checked R D)
  (ok : R5WKeys.Complete R d P) (t : Trim d (pureZero s names) C)

/-- The slot order and its prices are constructed after the bare run.
The inner block interpretation is required only on its actual support. -/
theorem selected_prices (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))
    (lim : LimitAt S₀ g₀ (R5WChart.middle _))
    (best : let T := T₀; letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
      Best T J₀ cost.rank () u)
    (physical : ∀ x : (Y₀).Occ, R5WPrices.Physical R D M.toHeadData x.val.1)
    (letters : Letters P t.alpha)
    (blocks : LocalBlocks R names ad k p h J₀ adm (selectedAudit s c ok t physical) letters f key cost) :
    Priced (selectedAudit s c ok t physical) letters :=
  run_on R names ad k p h J₀ adm _ _ read prio (active_test R names ad k p h J₀ adm
    (R5WArrivals.need R names ad k p h J₀ adm prio (R5WKeys.localKey names read) lim)) best blocks
end
end R5WGoodPart
