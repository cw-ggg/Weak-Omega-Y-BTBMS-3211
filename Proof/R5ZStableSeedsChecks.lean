import R5ZStableSeeds

/-! 专用解析器的精确接受域及直接程序检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZStableSeeds
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZStableScanY (line)
open R5TriProbe (L)
open Heads (fromY fromBT)
open LiftRun (toB toY)
open BTBMS (Forest)

theorem forward_graph (w : List ℕ) (d : Forest) : forward w = some d ↔
    ∃ k, w = line k ∧ d = headB k := by
  constructor
  · intro e
    have t := e
    unfold forward at t
    dsimp only at t
    split at t
    · next p => rw [p,forward_head] at e;exact ⟨_,p,(Option.some.inj e).symm⟩
    contradiction
  rintro ⟨k,rfl,rfl⟩;exact forward_head k

theorem backward_graph (d : Forest) (w : List ℕ) : backward d = some w ↔
    ∃ k, w = line k ∧ d = headB k := by
  constructor
  · intro e
    have t := e
    unfold backward at t
    dsimp only at t
    split at t
    · next p => rw [p,backward_head] at e;exact ⟨_,(Option.some.inj e).symm,p⟩
    contradiction
  rintro ⟨k,rfl,rfl⟩;exact backward_head k

#guard fromY (toB forward) [1,3] == some (L 0)
#guard fromBT (toB forward) (toY backward) (L 0) == some [1,3]
#guard fromY (toB forward) [1,4] == some (L 1)
#guard fromBT (toB forward) (toY backward) (L 1) == some [1,4]
#guard fromY (toB forward) [1,6,2,7] == some (Pairs.display 3 2)
#guard fromBT (toB forward) (toY backward) (Pairs.display 3 2) == some [1,6,2,7]
#guard fromY (toB forward) [1,3,2,6] == none
end R5ZStableSeeds
