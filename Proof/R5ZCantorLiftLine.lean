import R5ZCantorLiftBridge
import R5ZTipDepth
import R5ZStableLineBT
import R5ZStableLineY
import R5ZStableSeeds
/-! Both native readers, tree transport and both writers on the cofinal seed family.
    The ordinary packet codec here is restricted to the single odd tree with one
    ordinary unit as the price tail. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Cantor.Queries.LiftRun.Line
open Heads (Forward Backward)
open Weak (Word)
open BTBMS (Forest)
open R5ZTipDepth (Machine)
open R5ZStableScanY (line tower yCodec bCodec line_ok line_read one one_swap run_units)
open R5ZStableSeeds (headB encoded)
open R5ZTipStruct (batch_cons batch_nil resolveTrees forest)
open R5ZStableLineBT (trees read_head write_trees)

def towardB : Machine Word Forest :=
  ⟨yCodec,bCodec,R5ZStableScanY.read,R5ZStableLineBT.write,fun _ _ => 5⟩

def towardY : Machine Forest Word :=
  ⟨bCodec,yCodec,R5ZStableLineBT.read,R5ZStableLineY.writeY,fun _ _ => 5⟩

theorem send (r : Forward) (k : ℕ) : R5ZTipDepth.resolve yRun bRun towardB r (line k) = some (headB k) := by
  let f : R5ZTipStruct.Pass Word Forest := ⟨Codec.words.changeSmall Codec.forests,r⟩
  have u : resolveTrees yCodec bCodec f (line k) 5 [tower k] = some ([],trees k) := by
    rw [resolveTrees,forest]
    exact batch_cons (run_units yCodec bCodec f _ k (x:=[]) (z:=.empty) (x':=[1])
      (z':=one) rfl one_swap.1) (batch_nil _)
  change ((R5ZStableScanY.read (line k)).bind fun l =>
    (resolveTrees yCodec bCodec f (line k) 5 l).bind fun v => R5ZStableLineBT.write v.2) = _
  rw [line_read,Option.bind_some,u,Option.bind_some]
  exact (write_trees k).trans (congrArg some (encoded k))

theorem receive (s : Backward) (k : ℕ) :
    R5ZTipDepth.resolve bRun yRun towardY s (headB k) = some (line k) := by
  let f : R5ZTipStruct.Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,s⟩
  have u : resolveTrees bCodec yCodec f (headB k) 5 (trees k) = some ([],[tower k]) := by
    rw [resolveTrees,forest]
    exact batch_cons (run_units bCodec yCodec f _ k (x:=.empty) (z:=[]) (x':=one)
      (z':=[1]) rfl one_swap.2) (batch_nil _)
  have p : R5ZStableLineBT.read (headB k) = some (trees k) := by
    rw [←encoded];exact read_head _
  change ((R5ZStableLineBT.read (headB k)).bind fun l =>
    (resolveTrees bCodec yCodec f (headB k) 5 l).bind fun v => R5ZStableLineY.writeY v.2) = _
  rw [p,Option.bind_some,u,Option.bind_some]
  exact R5ZStableLineY.inverse (line_ok k).1 (line_ok k).2 (line_read k)

def forward (n : ℕ) := R5ZTipDepth.run yRun bRun towardB n
def backward (n : ℕ) := R5ZTipDepth.run bRun yRun towardY n

theorem up (n k : ℕ) : forward (n+1) (line k) = some (headB k) := by
  change yRun.step bRun (R5ZTipDepth.resolve yRun bRun towardB (forward n)) (forward n) (line k) = some (headB k)
  have h : yRun.stable (line k) = true := (line_ok k).2
  have g : bRun.stable (headB k) = true := R5ZStableSeeds.stableB k
  rw [step,if_pos h,send];simp [g]

theorem down (n k : ℕ) : backward (n+1) (headB k) = some (line k) := by
  change bRun.step yRun (R5ZTipDepth.resolve bRun yRun towardY (backward n)) (backward n) (headB k) = some (line k)
  have h : bRun.stable (headB k) = true := R5ZStableSeeds.stableB k
  have g : yRun.stable (line k) = true := (line_ok k).2
  rw [step,if_pos h,receive];simp [g]
end R5Z.Cantor.Queries.LiftRun.Line
