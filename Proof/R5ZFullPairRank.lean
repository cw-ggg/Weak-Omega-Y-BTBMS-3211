import R5ZFullPairRankSpectrum
/-! 两个具体输入的原字、字母、支撑和真实回调。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZFullPairRank
open R5Z.Cantor R5Z.Cantor.Queries
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)
open R5ZYLiftPosition (sourceAt block point)

theorem actual (p : Bool) :
    BTBMS.IsStd (target 0 p) ∧ (point p).val.val = [1,3,9+p.toNat] ∧
    weak.blocks (sourceAt p.toNat) = [[4,9,23+p.toNat]] ∧
    ordinary.blocks (target 0 p) = [headB 0 p] ∧
    weak.support (block p.toNat) = [] ∧ ordinary.support (headB 0 p) = [] ∧
    R5Z.YRestore.restoreY [block p.toNat] = sourceAt p.toNat ∧
    R5ZSupportBT.joinLetters [headB 0 p] = target 0 p :=
  ⟨standard 0 p,R5ZYLiftPosition.point_word p,(single p).blocks,blocksB 0 p,
    (single p).support,supportB 0 p,(single p).literal 0 p⟩

theorem run (p : Bool) (r : Forward) (s : Backward)
    (h : r [4,9,23+p.toNat] = some (headB 0 p)) (g : s (headB 0 p) = some [4,9,23+p.toNat]) :
    Heads.letterY (toB r) [4,9,23+p.toNat] [] = some (headB 0 p) ∧
    Heads.letterB (toY s) (headB 0 p) [] = some [4,9,23+p.toNat] ∧
    fromY (toB r) [1,3,9+p.toNat] = some (target 0 p) ∧
    fromBT (toB r) (toY s) (target 0 p) = some [1,3,9+p.toNat] :=
  ⟨(single p).letterY h,(single p).letterB g,outer h g⟩
end R5ZFullPairRank
