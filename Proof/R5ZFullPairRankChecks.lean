import R5ZFullPairRank
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFullPairRank.Checks
open R5Z.Cantor.Queries.Heads (fromY fromBT)
open R5Z.Cantor.Queries.LiftRun (toB toY)

theorem digits : Copy.series false 4 = [1,3,8,20,48,112] ∧
    Copy.series true 4 = [1,3,9,27,81,243] := by decide +kernel

theorem path : R5TriProbe.follow (R5TriProbe.A 1 2) [0] = some (target 0 false) ∧
    R5TriProbe.follow (R5TriProbe.A 1 2) [1,1,0,0,1,0] = some (target 0 true) :=
  ⟨near false,near true⟩

#guard fromY (toB fun _ => some (headB 0 false)) [1,3,9] == some (target 0 false)
#guard fromY (toB fun _ => some (headB 0 true)) [1,3,10] == some (target 0 true)
#guard fromBT (toB fun _ => some (headB 0 false)) (toY fun _ => some [4,9,23]) (target 0 false) == some [1,3,9]
#guard fromBT (toB fun _ => some (headB 0 true)) (toY fun _ => some [4,9,24]) (target 0 true) == some [1,3,10]
#guard fromBT (toB fun _ => some (headB 0 false)) (toY fun _ => some [4,9,24]) (target 0 true) == none
end R5ZFullPairRank.Checks
