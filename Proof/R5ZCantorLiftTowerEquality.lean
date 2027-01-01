import R5ZCantorLiftTowerMiddle
/-! The physical reverse bound for every finite positive integer index. -/
set_option autoImplicit false
set_option maxHeartbeats 9500000
namespace R5ZTowerChallenge
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYCover
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
variable {k j : ℕ}
namespace Challenge
variable {C : Challenge k j}
local notation "H₀" => C.M.toHeadData
noncomputable section
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

theorem PoolData.impossible (A : C.PoolData) : False := by
  obtain ⟨Y,h⟩ := middle_exists A.X A.priority
  obtain ⟨pi,p,_,D,z,r,f⟩ := R5ZHZYRaw.front (A.front Y) A.chosen A.priority A.screen
  let L := R5ZHZYLayout.layout (A.front Y).audit (quota (A.front Y) A.screen) pi p.1.read A.X.gl
  have m := h A.screen pi p L
  exact A.no_run (B := assemble (A.front Y) A.screen pi p L) rfl r (f m) m

theorem impossible (C : Challenge k j) : False := by
  obtain ⟨A⟩ := C.start
  exact A.impossible
end
end Challenge

theorem equality (k : ℕ) : R5Translator.EqualRank (b (k+2)) (target k true) := by
  by_contra ne
  obtain ⟨i,r⟩ := challenges ne
  obtain ⟨C⟩ := r i le_rfl
  exact C.impossible
end R5ZTowerChallenge
