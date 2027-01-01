import R5ZCantorLiftSelfDepth
import R5ZSelfPacketBTChecks
/-! The old readers and writers keep priority. A low continuation uses a new
    stack level even if its head has the same grade as the preceding head. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 23000
namespace R5Z.Cantor.Queries.LiftRun.Self
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (Port)
open R5ZSelfReadY (w forestY forestB)
open R5ZSelfPassBT (H T inflateHead deflateHead)
open R5ZSelfPacketBT (readBT writeBT)

def yPort : Port Word := { Tower.yPort with
  read := fun x => Tower.yPort.read x <|> R5ZSelfReadY.read x
  write := fun ts => Tower.yPort.write ts <|> R5ZSelfWriteY.writeBudget (depth ts) ts
  fuel := fun x ts => max (Tower.yPort.fuel x ts) (2 * depth ts + 3) }

def bPort : Port Forest := { Tower.bPort with
  read := fun x => Tower.bPort.read x <|> (inflateHead x).bind readBT
  write := fun ts => Tower.bPort.write ts <|> (writeBT (depth ts) ts).bind deflateHead
  fuel := fun x ts => max (Tower.bPort.fuel x ts) (2 * depth ts + 3) }

theorem oldY : R5ZFullRealY.depth forestY = 2 := by
  rw [R5ZFullRealY.depth,WellFounded.fix_eq]
  dsimp only [forestY,R5ZSelfReadY.tree,R5ZSelfReadY.shape]
  rw [WellFounded.fix_eq];dsimp only;rw [WellFounded.fix_eq]

theorem oldB : Tower.depth forestB = 2 := by
  rw [Tower.depth,WellFounded.fix_eq]
  dsimp only [forestB,R5ZSelfReadY.target,R5ZSelfReadY.shape]
  rw [WellFounded.fix_eq];dsimp only;rw [WellFounded.fix_eq]

theorem nextY : Tower.yPort.read w = none := by
  have a := (R5ZYLiftPosition.full_case (p:=true) (w:=w) ⟨[38,79],rfl⟩ source.fin source.stable).2.2
  have b : R5ZFullReadY.read w = none := by rw [R5ZFullReadY.read,R5ZSelfReadY.events];rfl
  simp only [Tower.yPort,Full.yPort,a,b];rfl
theorem nextB : Tower.bPort.read H = none := by rfl

theorem nextPutY : Tower.yPort.write forestY = none := by
  simp only [Tower.yPort,R5ZFullRealY.writeY,oldY];rfl

theorem nextPutB : Tower.bPort.write forestB = none := by
  simp only [Tower.bPort,oldB];rfl
end R5Z.Cantor.Queries.LiftRun.Self
