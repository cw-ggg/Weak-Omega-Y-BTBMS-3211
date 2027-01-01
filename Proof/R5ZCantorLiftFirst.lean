import R5ZCantorLiftNative
import R5ZCantorSevenHead
/-! The first finite head computations reach the empty promotion and do not
    inspect either stable resolver. This also supplies a whole native interval. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5ZFan (doubleRoot)

def second : Forest := .node [doubleRoot,[(1,.empty),(1,.empty)]]

theorem up_min : yRun.raise [4] = some (⟨[],[]⟩,[]) := by rfl
theorem up_root : bRun.raise least = some (⟨[],[]⟩,[]) := by rfl
theorem down_min : yRun.lower ⟨[],[]⟩ [] = some [4] := by decide +kernel
theorem down_root : bRun.lower ⟨[],[]⟩ [] = some least := by decide +kernel

theorem firstY (r f : Forward) : yRun.step bRun r f [4] = some least := by
  rw [step,if_neg (by decide +kernel),up_min,Option.bind_some]
  exact down_root

theorem firstB (r f : Backward) : bRun.step yRun r f least = some [4] := by
  rw [step,if_neg (by decide +kernel),up_root,Option.bind_some]
  exact down_min

theorem leastY (r : Forward) : toB r [4] = some least := firstY r (yRun.run bRun r (yRun.budget [4]))
theorem leastB (r : Backward) : toY r least = some [4] := firstB r (bRun.run yRun r (bRun.budget least))

theorem through (r : Forward) (s : Backward) {x : Word} {y : Forest}
    (p : Seven.program.toOrdinary x = some y) :
    Heads.fromY (toB r) x = some y ∧ Heads.fromBT (toB r) (toY s) y = some x :=
  Seven.always (leastY r) (leastB s) p
end R5Z.Cantor.Queries.LiftRun
