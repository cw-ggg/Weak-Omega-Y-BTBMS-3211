import R5ZCantorLiftTowerExclude
import R5ZHZYFront
import R5ZHZYRoute
/-! On a counterexample column the selected pool, the actual priority code and
    the initial table can all be chosen before the middle row is known. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace R5ZTowerChallenge.Challenge
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WModelReview R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5ZHZYCover R5ZHZYScan R5ZHZYFront
noncomputable section
variable {k j : ℕ} (C : Challenge k j)
local notation "H₀" => C.M.toHeadData
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

structure PoolData where
  X : Base C.M C.R k
  words : X.d = C.d
  marks : X.t = C.t
  named : X.names = C.names
  chosen : Chosen X
  priority : Bare.Endpoint.Local.Eval H₀ {old} mark X.p.code
  seed : R5WFreeze.Seed C.R H₀ decoder X.u
  shift : letI := numBot (H := H₀) X.pre.h
          X.pre.D.shift = (PA.numbers C.R.toRaw).plus

theorem start : Nonempty C.PoolData := by
  obtain ⟨X,d,t,n,c,r,s,f⟩ := R5ZHZYFront.prepare C.global C.names C.col C.h C.mix
  exact ⟨⟨X,d,t,n,c,r,s,f⟩⟩

namespace PoolData
variable {C} (A : C.PoolData)

theorem initial : Selected A.X := selected A.X A.priority A.seed

theorem screen (i) : (R5ZHZYScr.screen (k+1) j).pass (Tests C.V) (A.X.d i) := by
  rw [A.words];exact C.pass i

abbrev Table := Input H₀ C.R A.X.d A.X.u (k+1) j

theorem exclude (B : A.Table) (eq : B.D = A.X.pre.D) {w : B.E → Row H₀}
    (v : B.Done w) (s : B.Squares w) : False := by
  letI := numBot (H := H₀) B.h
  have sel : ∀ i, (R5WBlocks.pool C.R A.X.d H₀ A.X.key A.X.r).selected B.D (A.X.u i) := by
    rw [eq];exact A.chosen
  have huge : ∀ x, ∃ i, x ≤ A.X.d i := by rw [A.words];exact C.unbounded
  obtain ⟨P,post,lt⟩ := R5ZHZYRoute.build C.global (by omega) A.X.key A.X.r B A.X.history
    huge A.X.cmp A.X.cost A.X.profile v s sel
  obtain ⟨y,ay,ticket,step⟩ := A.seed
  refine P.stop C.names B.adm ⟨y,by rw [B.adm];exact ay,fun i => post _ (ticket i),?_⟩
  intro i l h
  obtain ⟨x,b,e,f,z⟩ := step i l h
  exact (show (P.T P.first).key (y l) < (P.T P.first).key (y i) from by
    rw [e,f];exact lt _ _ (e ▸ ticket l) (f ▸ ticket i) z)
end PoolData
end
end R5ZTowerChallenge.Challenge
