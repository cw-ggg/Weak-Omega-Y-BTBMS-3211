import R5ZCantorLiftSides
import R5ZLiftNatural
import R5ZLiftJointY
import R5ZLiftJointBT
import R5ZLiftJointBTOrder
import R5ZLiftRenameBTStable
import R5ZLiftRenameBT
/-! The two native promotion images and the full suborder of heads
    at any finite depth, including all stable heads. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)

theorem rulesY : Rules yRun yFace Y R5ZYFirst.Native where
  toSide := sideY
  toImageOrder := R5ZLiftJointY.imageOrder
  toRenameRaised := R5ZLiftJointY.renameRaised
  single := singleY
  declines := weak_finite
  uses _ h _ _ e := usesY h e
  lower _ h _ _ e := lowerY h e
  cover _ h _ _ e := (R5ZCoverY.of_raise h e).1
  self := stableY
  point := pointY

theorem rulesB : Rules bRun bFace B R5ZSupportBT.Supplied where
  toSide := sideB
  toImageOrder := R5ZLiftJointBT.imageOrder
  toRenameRaised := R5ZLiftRenameBT.renameRaised
  single := singleB
  declines := ordinary_finite
  uses _ h _ _ e := usesB h e
  lower _ h _ _ e := lowerBT h e
  cover _ h _ _ e := R5ZCoverBT.cover_of_raise h e
  self _ h _ _ e := R5ZLiftRenameBT.stable_raise_iff h e
  point := pointB

theorem invariantY (n : ℕ) : Invariant yFace Y (yRun.Level yFace n) := rulesY.inv n

theorem invariantB (n : ℕ) : Invariant bFace B (bRun.Level bFace n) := rulesB.inv n
end R5Z.Cantor.Queries.LiftRun
