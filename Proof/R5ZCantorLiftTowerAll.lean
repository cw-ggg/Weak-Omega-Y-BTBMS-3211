import R5ZCantorLiftTowerRank
/-! All weak children of the parent (1,4), including both short inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open R5ZFullPairRank (target)
open R5ZYLiftPosition (b)
open R5TriProbe (L)

def output : ℕ → BTBMS.Forest
  | 0 => .node [[]]
  | 1 => L 0
  | k+2 => target k true

theorem base : toOrdinary 0 [1] = some (.node [[]]) ∧ toWeak 0 (.node [[]]) = some [1] := by
  have valid : Weak.valid [1] := (Weak.valid_iff _).mpr ⟨R5ZYLiftPosition.weak 0,R5ZYLiftPosition.small.2.1⟩
  have first : toOrdinary 0 [1] = some (.node [[]]) := by
    unfold toOrdinary R5ZOuterFuel.Native.runY Heads.fromY checkY
    rw [if_pos valid];rfl
  refine ⟨first,checked.mpr ⟨?_,first⟩⟩
  rfl

theorem all (n k : ℕ) : toOrdinary (n+1) (b k) = some (output k) ∧
    toWeak (n+1) (output k) = some (b k) := by
  match k with
  | 0 =>
    rw [R5ZYLiftPosition.small.2.1]
    exact ⟨R5ZOuterFuel.Native.growY yPort bPort (Nat.zero_le _) base.1,
      R5ZOuterFuel.Native.growBT yPort bPort (Nat.zero_le _) base.2⟩
  | 1 =>
    rw [R5ZYLiftPosition.small.2.2.2]
    exact ⟨(seed n 0).1,(seed n 0).2.1⟩
  | k+2 => exact diagonal n k

theorem index (n i j : ℕ) : toOrdinary (n+1) (b i) = some (output j) ↔ i = j := by
  constructor
  · intro h
    have u := (all n i).2
    rw [Option.some.inj ((all n i).1.symm.trans h),(all n j).2] at u
    exact R5ZYLiftPosition.increasing.2.1.injective (Option.some.inj u.symm)
  rintro rfl;exact (all n i).1

theorem reverse_index (n i j : ℕ) : toWeak (n+1) (output j) = some (b i) ↔ i = j := by
  rw [(all n j).2,Option.some.injEq,R5ZYLiftPosition.increasing.2.1.injective.eq_iff,eq_comm]
end R5Z.Cantor.Queries.LiftRun.Tower
