import R5ZCantorLiftEvenPrior
/-! A reader extension on the weak side, coupled to ordinary even children.
The earlier machine keeps priority on both reading and writing. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZTipStruct (Tree Ext)
open R5ZTipDepth (Port forward backward)
open R5ZEvenBT (weakTrees trees)
open Weak (Word)
open BTBMS (Forest)

abbrev Reader := Word → Option (List (Tree Word))
def yPort (more : Reader) : Port Word := { Self.yPort with
  read := fun x => Self.yPort.read x <|> more x
  fuel := fun x ts => max (Self.yPort.fuel x ts) 4 }

def bPort : Port Forest := { Self.bPort with
  read := fun x => Self.bPort.read x <|> R5ZEvenBT.read x
  write := fun ts => Self.bPort.write ts <|> R5ZEvenBT.write ts
  fuel := fun x ts => max (Self.bPort.fuel x ts) 4 }

variable (more : Reader)
abbrev send := forward (yPort more) bPort
abbrev back := backward bPort (yPort more)

theorem getB (n : ℕ) : bPort.read (R5ZEvenBT.head n) = some (trees n) := by
  simp only [bPort,skip_read,R5ZEvenBT.read_head];rfl

theorem putB (n : ℕ) : bPort.write (trees n) = some (R5ZEvenBT.head n) := by
  simp only [bPort,skip_write,R5ZEvenBT.write_head];rfl

theorem getY (p : Bool) : (yPort more).read (letter p.toNat) = some (weakTrees p.toNat) := by
  have e : R5ZStableScanY.read (letter p.toNat) = some (weakTrees p.toNat) := by
    cases p
    · exact R5ZStableLineY.eight.2.2.1
    exact R5ZStableScanY.actual
  simp only [yPort,Self.yPort,Tower.yPort,Full.yPort,e];rfl

theorem yExt : Self.Extends (forward Self.yPort Self.bPort) (send more) := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ => le_max_left _ _⟩
  · intro x ts h
    change Self.yPort.read x = _ at h
    simp only [send,forward,yPort,h];rfl
  intro ts x h
  change Self.bPort.write ts = _ at h
  simp only [send,forward,bPort,h];rfl

theorem bExt : Self.Extends (backward Self.bPort Self.yPort) (back more) := by
  refine ⟨rfl,rfl,?_,fun _ _ h => h,fun _ _ => le_max_left _ _⟩
  intro x ts h
  change Self.bPort.read x = _ at h
  simp only [back,backward,bPort,h];rfl

def toOrdinary (n : ℕ) := R5ZOuterFuel.Native.runY (yPort more) bPort n
def toWeak (n : ℕ) := R5ZOuterFuel.Native.runBT (yPort more) bPort n

theorem retains (n : ℕ) : Ext (Self.toOrdinary n) (toOrdinary more n) ∧
    Ext (Self.toWeak n) (toWeak more n) := by
  have a := Self.pair ((yExt more).run yRun bRun n)
  have b := Self.pair ((bExt more).run bRun yRun n)
  exact ⟨(R5ZOuterFuel.fromY a).grow 0 1 (by decide),(R5ZOuterFuel.fromBT a b).grow 0 1 (by decide)⟩
end R5Z.Cantor.Queries.LiftRun.Even
