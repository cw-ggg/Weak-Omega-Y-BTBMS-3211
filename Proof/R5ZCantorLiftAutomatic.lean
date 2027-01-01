import R5ZCantorLiftFrontierDirect
import R5ZTermOuter
/-! For arbitrary readers and writers, a checked recursive evaluation with
no fuel supplied by the user. Native validity is tested at both outer gates. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5Z.Cantor.Queries.LiftRun.Automatic
open R5ZTipDepth (Port forward backward)
open R5ZTermGeneral (depthY depthB depthY_isSome depthB_isSome depthY_iff depthB_iff)
open R5ZTermOuter (Budget decideY decideBT)
open R5ZOuterFuel.Native (runY runBT)
open Frontier (Starts)
open Frontier.Decide (safeY safeB starts)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
variable (p : Port Word) (q : Port Forest)

def ofStarts (s : Starts (forward p q) (backward q p)) : Budget p q where
  depthY x := (depthY p q s.1 x).getD 0
  depthB y := (depthB p q s.2 y).getD 0
  enoughY := by
    intro x v
    obtain ⟨n,a⟩ := Option.isSome_iff_exists.mp ((depthY_isSome s.1).mpr v)
    rw [a];exact ((depthY_iff s.1).mp a).2.1
  enoughB := by
    intro y v
    obtain ⟨n,a⟩ := Option.isSome_iff_exists.mp ((depthB_isSome s.2).mpr v)
    rw [a];exact ((depthB_iff s.2).mp a).2.1

def budget := ofStarts (safeY p q) (safeB p q) (starts p q)

def toOrdinary := decideY (budget p q)
def toWeak := decideBT (budget p q)

variable {x : Word} {y : Forest}

theorem acceptY : toOrdinary p q x = some y ↔ ∃ n, runY (safeY p q) (safeB p q) n x = some y :=
  R5ZTermOuter.decideY_graph (budget p q)

theorem acceptB : toWeak p q y = some x ↔ R5ZSupportBT.Native y ∧
    ∃ n, runBT (safeY p q) (safeB p q) n y = some x := R5ZTermOuter.decideBT_graph (budget p q)

theorem rejectY : toOrdinary p q x = none ↔ ∀ n, runY (safeY p q) (safeB p q) n x = none :=
  R5ZTermOuter.decideY_reject (budget p q)

theorem rejectB : toWeak p q y = none ↔ ¬ R5ZSupportBT.Native y ∨
    ∀ n, runBT (safeY p q) (safeB p q) n y = none := R5ZTermOuter.decideBT_reject (budget p q)

theorem graph (e : ∀ x y, Frontier.Decide.pair p q x y = true) (w : Word) (t : Forest) :
    (toOrdinary p q w = some t ↔ EqualRank w t) ∧ (toWeak p q t = some w ↔ EqualRank w t) := by
  have c := (Frontier.Decide.safe_iff p q).mpr ((Frontier.Decide.pairs p q).mp e)
  have a := Execution.graph (p:=safeY p q) (q:=safeB p q) c w t
  rw [acceptY,acceptB,a.1,a.2.1]
  exact ⟨Iff.rfl,and_iff_right_of_imp (fun ⟨_,u,_,h,_⟩ => ⟨u,h.symm⟩)⟩
end R5Z.Cantor.Queries.LiftRun.Automatic
