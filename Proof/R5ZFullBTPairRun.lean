import R5ZFullBTPair
import R5ZFullWriteYPair
import R5ZFullPairRankOuter

/-! 接两向原生字母程序，弱头读写分别使用实际扫描和严格记录补格。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
namespace R5ZFullBTPair
open R5Z.Cantor.Queries
open R5ZStableScanY (go back yCodec bCodec)
open R5ZTipStruct (resolveTrees)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5ZYLiftPosition (block sourceAt)
open BTBMS (Forest)

def forwardWith (r : Forward) : Forward := fun w =>
  ((R5ZFullReadY.read w).bind (resolveTrees yCodec bCodec (go r) w 7)).bind fun a => write a.2

def backwardWith (s : Backward) : Backward := fun d =>
  ((read d).bind (resolveTrees bCodec yCodec (back s) d 7)).bind fun a => R5ZFullWriteY.writeY a.2

theorem weak_pair (k : ℕ) (p : Bool) : weakTrees k p = R5ZFullWriteY.pair k p := by
  cases p <;> rfl

theorem actual (p : Bool) : R5ZFullReadY.read (block p.toNat) = some (weakTrees 0 p) := by
  rw [R5ZFullReadY.actual];cases p <;> rfl

theorem forward_head (p : Bool) (r : Forward) : forwardWith r (block p.toNat) = some (head 0 p) := by
  rw [forwardWith,actual,Option.bind_some,(resolve 0 p r (fun _ => none)).1,Option.bind_some]
  exact write_trees 0 p

theorem backward_head (p : Bool) (s : Backward) : backwardWith s (head 0 p) = some (block p.toNat) := by
  rw [backwardWith,(swap 0 p (fun _ => none) s).2,Option.bind_some]
  change R5ZFullWriteY.writeY (weakTrees 0 p) = _
  rw [weak_pair,R5ZFullWriteY.write_pair]

theorem runWith (p : Bool) (r : Forward) (s : Backward) :
    fromY (toB (forwardWith r)) (sourceAt p.toNat) = some (original 0 p) ∧
    fromBT (toB (forwardWith r)) (toY (backwardWith s)) (original 0 p) = some (sourceAt p.toNat) := by
  have e : head 0 p = R5ZFullPairRank.headB 0 p := by rw [encoded];rfl
  have a := forward_head p r
  have b := backward_head p s
  rw [e] at a b
  exact R5ZFullPairRank.outer a b

def forward := forwardWith (fun _ => none)
def backward := backwardWith (fun _ => none)
def toOrdinary := fromY (toB forward)
def toWeak := fromBT (toB forward) (toY backward)

theorem run (p : Bool) : toOrdinary (sourceAt p.toNat) = some (original 0 p) ∧
    toWeak (original 0 p) = some (sourceAt p.toNat) := runWith p _ _

theorem nine :
    let E : Forest := .node [[],[(0,.node [[(1,.empty),(1,.empty)]]),(0,.empty)]]
    toOrdinary [1,3,9] = some E ∧ toWeak E = some [1,3,9] := run false

theorem ten :
    let E : Forest := .node [[],[(0,.node [[(1,.empty),(1,.empty)]]),(0,.node [[(1,.empty)]])]]
    toOrdinary [1,3,10] = some E ∧ toWeak E = some [1,3,10] := run true
end R5ZFullBTPair
