import R5ZCantorLiftSecond
import R5ZSiteTwo
/-! Rank-paired inputs in the two-head segment are handled by the recursive
    promotion algorithm with any choice of terminal resolvers. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5Z.Cantor.Queries.LiftRun
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward fromY fromBT)
open R5Translator (EqualRank)
open R5ZSiteTwo (endY endB)

theorem interval (r : Forward) (s : Backward) {x : Word} {y : Forest}
    (p : R5ZSiteTwo.program.toOrdinary x = some y) :
    fromY (toB r) x = some y ∧ fromBT (toB r) (toY s) y = some x :=
  R5ZSiteTwo.always (leastY r) (secondY r) (leastB s) (secondB s) p

theorem belowY (r : Forward) (s : Backward) {x : Word} {y : Forest}
    (p : EqualRank x y) (k : x < endY) :
    fromY (toB r) x = some y ∧ fromBT (toB r) (toY s) y = some x :=
  interval r s ((R5ZSiteTwo.forward _ _).mpr ⟨p,k⟩)

theorem belowB (r : Forward) (s : Backward) {x : Word} {y : Forest}
    (p : EqualRank x y) (k : y < endB) :
    fromY (toB r) x = some y ∧ fromBT (toB r) (toY s) y = some x :=
  interval r s ((R5ZSiteTwo.program.inverse _ _).mpr ((R5ZSiteTwo.backward _ _).mpr ⟨p,k⟩))

theorem graphY (r : Forward) {x : Word} (a : ∃ t : Y.point, Y.raw t = x)
    (k : x < endY) (y : Forest) : fromY (toB r) x = some y ↔ EqualRank x y := by
  obtain ⟨b,p⟩ := (R5ZSiteTwo.acceptsY _).mpr ⟨a,k⟩
  have e := (interval r (fun _ => none) p).1
  refine ⟨fun h => ?_,fun q => (belowY r (fun _ => none) q k).1⟩
  obtain rfl := Option.some.inj (h.symm.trans e)
  exact R5ZSiteTwo.program.sound p

theorem graphB (r : Forward) (s : Backward) {y : Forest} (a : ∃ t : B.point, B.raw t = y)
    (k : y < endB) (x : Word) : fromBT (toB r) (toY s) y = some x ↔ EqualRank x y := by
  obtain ⟨b,p⟩ := (R5ZSiteTwo.acceptsB _).mpr ⟨a,k⟩
  have w := (R5ZSiteTwo.program.inverse _ _).mpr p
  have e := (interval r s w).2
  refine ⟨fun h => ?_,fun q => (belowB r s q k).2⟩
  obtain rfl := Option.some.inj (h.symm.trans e)
  exact R5ZSiteTwo.program.sound w

theorem reaches_first_cut (r : Forward) (s : Backward) :
    fromY (toB r) Seven.endY = some Seven.endB ∧ fromBT (toB r) (toY s) Seven.endB = some Seven.endY :=
  belowY r s Seven.edge (by decide)
end R5Z.Cantor.Queries.LiftRun
