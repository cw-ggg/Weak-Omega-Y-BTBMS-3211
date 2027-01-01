import R5ZCantorLiftTowerChallenge
import R5ZHZYScan
import R5ZHZYTrace
/-! It suffices to construct one local execution for one selected pool of an
actual descending column. The order of an arbitrary input pool is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZTowerChallenge
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WModelReview R5WPool R5WBranches R5ZHZYCover
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
open R5ZHZYScan (Row)
noncomputable section
variable {k j : ℕ}
namespace Challenge
variable {C : Challenge k j}
local notation "H₀" => C.M.toHeadData
local instance : LinearOrder (Num C.V) := numOrder H₀
local instance : Zero (Num C.V) := C.zero

open R5ZHZYTrace in
theorem clock (C : Challenge k j) (f : Rules (k+1)) (z : Old C.V) :
    ∃! T : Tab C.M.toHeadData (k+1), Run f z T := finite_blocks C.M C.global f z

namespace Selection
variable (S : C.Selection)
local instance : LinearOrder S.L := S.order

abbrev Table := R5ZHZYScan.Input H₀ C.R C.d S.u (k+1) j

theorem exclude (X : S.Table) (e : X.D = S.D) {w : X.E → Row H₀}
    (done : X.Done w) (locally : X.Local S.key S.p w) : False := by
  letI := numBot (H := H₀) C.h
  have sel : ∀ i, (R5WBlocks.pool C.R C.d H₀ S.key S.p).selected X.D (S.u i) := by
    rw [e]; exact S.selected
  obtain ⟨P,post,lt⟩ := R5ZHZYScan.build C.global (by omega) S.key S.p X C.col.book C.unbounded
    S.cmp C.profile done locally sel
  have ad : X.D.admissible = Admissible H₀ := by rw [e];exact S.adm
  obtain ⟨y,ay,ticket,step⟩ := S.seed
  refine P.stop C.names ad ⟨y,by rw [ad];exact ay,fun i => post _ (ticket i),?_⟩
  intro i l h
  obtain ⟨x,v,a,b,f⟩ := step i l h
  exact (show (P.T P.first).key (y l) < (P.T P.first).key (y i) from by
    rw [a,b]; exact lt _ _ (a ▸ ticket l) (b ▸ ticket i) f)

theorem extend (X : S.Table) (e : X.D = S.D) {w : X.E → Row H₀} (p : X.Prefix w)
    (l : ∀ v, X.Done v → (∀ i, R5ZHZYScan.Times.before X.code 0 i → v i = w i) →
      X.Local S.key S.p v) : False := by
  obtain ⟨v,t,a⟩ := X.completeRun p
  exact S.exclude X e t (l v t a)
end Selection

def Solution (C : Challenge k j) := ∃ S : C.Selection, ∃ X : S.Table,
  letI := S.order
  X.D = S.D ∧ ∃ w, X.Done w ∧ X.Local S.key S.p w
end Challenge

theorem recover (ok : ∀ i, ∃ j ≥ i, ∀ C : Challenge k j, C.Solution) :
    R5Translator.EqualRank (b (k+2)) (target k true) := by
  by_contra h
  obtain ⟨i,q⟩ := challenges h
  obtain ⟨j,l,f⟩ := ok i
  obtain ⟨C⟩ := q j l
  obtain ⟨S,X,e,_,d,p⟩ := f C
  exact S.exclude X e d p
end
end R5ZTowerChallenge
