import R5ZCantorLiftDeepBody
import R5ZCantorLiftFrontierSafe
import R5ZCantorLiftEvenRank
import R5ZNestWrite
import R5ZNestRank
import R5ZNestGrid
/-! Augment the two physical readers and writers. The added weak reader
operates on the rows of its input, with no bound on their number. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZTipDepth (Port forward backward)
open R5ZTipStruct (Ext)
open R5ZEvenFamily (readMany)
open Weak (Word)
open BTBMS (Forest)
open Frontier.Decide (safeY safeB)

def yRead : Port Word := { Even.yPort readMany with
  read := fun x => (Even.yPort readMany).read x <|> R5ZEvenY.readEven x
  write := fun ts => Self.yPort.write ts <|> R5ZEvenY.writeY ts }

def bRead : Port Forest := { Even.bPort with
  read := fun x => Even.bPort.read x <|> R5ZEvenBody.read x
  write := fun ts => Even.bPort.write ts <|> R5ZEvenBody.write ts }

abbrev yPort := safeY yRead bRead
abbrev bPort := safeB yRead bRead
abbrev send := forward yPort bPort
abbrev back := backward bPort yPort

theorem initial : Frontier.Starts send back := Frontier.Decide.starts yRead bRead

theorem yExt : Self.Extends Even.weakMachine send := by
  apply Frontier.guarded_ext yRun Frontier.Decide.weakTest (forward yRead bRead)
    Codec.words_ok R5ZEvenTerm.initialY _ rfl
  refine ⟨rfl,rfl,?_,?_,fun _ _ => le_rfl⟩
  · intro x l h
    change (Even.yPort readMany).read x = _ at h
    simp only [forward,yRead,h];rfl
  intro ts y h
  change Even.bPort.write ts = _ at h
  simp only [forward,bRead,h];rfl

theorem bExt : Self.Extends Even.ordinaryMachine back := by
  apply Frontier.guarded_ext bRun Frontier.Decide.ordinaryTest (backward bRead yRead)
    Codec.forests_ok R5ZEvenTerm.initialB _ rfl
  refine ⟨rfl,rfl,?_,?_,fun _ _ => le_rfl⟩
  · intro x l h
    change Even.bPort.read x = _ at h
    simp only [backward,bRead,h];rfl
  intro ts y h
  change Self.yPort.write ts = _ at h
  simp only [backward,yRead,h];rfl

def toOrdinary (n : ℕ) := R5ZOuterFuel.Native.runY yPort bPort n
def toWeak (n : ℕ) := R5ZOuterFuel.Native.runBT yPort bPort n

theorem retains (n : ℕ) : Ext (Even.toBT n) (toOrdinary n) ∧ Ext (Even.toY n) (toWeak n) := by
  have a := Self.pair (yExt.run yRun bRun n)
  have b := Self.pair (bExt.run bRun yRun n)
  exact ⟨(R5ZOuterFuel.fromY a).grow 0 1 (by decide),(R5ZOuterFuel.fromBT a b).grow 0 1 (by decide)⟩
end R5Z.Cantor.Queries.LiftRun.Deep
