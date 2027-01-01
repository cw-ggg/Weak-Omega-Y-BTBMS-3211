import R5ZCantorLiftTowerPool
import R5ZHZYLayout
import R5ZHZYPanel
/-! From a middle row to the actual low-slot coordinates, schedule and scan.
    The price order on low slots does not encode the whole lexicographic word. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace R5ZTowerChallenge.Challenge.PoolData
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WModelReview R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5ZHZYCover R5ZHZYScan R5ZHZYFront
open R5ZHZYCore (Clock Middle RawData)
open R5ZHZYPanel (Finish)
noncomputable section
variable {k j : ℕ} {C : Challenge k j} (A : C.PoolData)
local notation "H₀" => C.M.toHeadData
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

abbrev front (a : Mid A.X.pre.pick) : Front C.M C.R k := ⟨A.X,a⟩

theorem prices (a : Mid A.X.pre.pick) :
    ∃ pi, R5ZHZYL.Prices (M := C.M) (A.front a).audit (quota (A.front a) A.screen) pi :=
  R5ZHZYFront.prices (A.front a) A.chosen A.screen

def table (a : Mid A.X.pre.pick) : A.Table :=
  let u := (A.prices a).choose
  let v := (A.prices a).choose_spec
  let L := R5ZHZYLayout.layout (A.front a).audit (quota (A.front a) A.screen) u v.1.read C.global
  assemble (A.front a) A.screen u v L

theorem data (a : Mid A.X.pre.pick) :
    (A.table a).mid = a.chosen ∧ (A.table a).D = A.X.pre.D ∧
    beginning (A.table a) = A.X.pre ∧ (A.table a).Y = (A.front a).rows :=
  ⟨rfl,rfl,assembled (A.front a) A.screen _ (A.prices a).choose_spec _,rfl⟩

theorem no_run {B : A.Table} (eq : B.D = A.X.pre.D) {D : Clock B} {z : Old C.V}
    (r : RawData D z) (p : Finish D z) (m : Middle B) : False := by
  obtain ⟨_,_,_,_,_,_,w,v,_⟩ := R5ZHZYCore.execute C.M C.global r m
  obtain ⟨f,g⟩ := R5ZHZYPanel.squares C.global r v p
  exact A.exclude B eq v ⟨f,fun e h a _ => g e h a⟩

theorem obstruction (a : Mid A.X.pre.pick) {D : Clock (A.table a)} {z : Old C.V}
    (r : RawData D z) (p : Finish D z) : ¬ Middle (A.table a) :=
  fun m => A.no_run (A.data a).2.1 r p m
end
end R5ZTowerChallenge.Challenge.PoolData
