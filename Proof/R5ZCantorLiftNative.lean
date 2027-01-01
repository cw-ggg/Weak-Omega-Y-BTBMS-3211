import R5ZCantorLiftLower
import R5ZStableYCount
import R5ZStableBT
/-! Both promotions, finite transport, and the checked stable branch.
    The stable resolvers are parameters and can themselves fail. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZRenameBT (least)
open R5ZZoneBTRun (RealHead)
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)

def yRun : LiftRun Word :=
  ⟨Site.ySite,R5ZRaisedY.promote,R5ZRaisedY.demote,R5ZStableY.stable,R5ZStableY.rank⟩

def bRun : LiftRun Forest :=
  ⟨Site.bSite,upB,downB,R5ZStableBT.stable,R5ZStableBT.budget⟩

theorem ordinary : bRun.Declines RealHead where
  raise d u _ := by
    obtain ⟨z,_,_,_,t,i,_⟩ := R5ZRaiseNativeBT.run u
    exact ⟨R5ZTreeBT.book d,R5ZFan.scanLetters z,show upB d = _ from by rw [upB,t];rfl⟩
  drop d u f b w e h k := by
    obtain ⟨z,_,_,_,t,i,_⟩ := R5ZRaiseNativeBT.run u
    change upB d = some (b,w) at e
    rw [upB,t,Option.map_some] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact R5ZStableBT.drop i f k

def toB (r : Forward) : Forward := yRun.head bRun r
def toY (r : Backward) : Backward := bRun.head yRun r

theorem toY_eq (r : Backward) {d : Forest} (v : RealHead d) :
    toY r d = bRun.step yRun r (toY r) d := ordinary.equation yRun r v

theorem terminalY (r : Forward) {x : Word} (h : R5ZStableY.stable x = true) :
    toB r x = (r x).filter R5ZStableBT.stable := by
  change yRun.stable x = true at h
  change yRun.step bRun r (yRun.run bRun r (yRun.budget x)) x = _
  rw [step,if_pos h];rfl

theorem terminalB (r : Backward) {d : Forest} (h : R5ZStableBT.stable d = true) :
    toY r d = (r d).filter R5ZStableY.stable := by
  change bRun.stable d = true at h
  change bRun.step yRun r (bRun.run yRun r (bRun.budget d)) d = _
  rw [step,if_pos h];rfl
end R5Z.Cantor.Queries.LiftRun
