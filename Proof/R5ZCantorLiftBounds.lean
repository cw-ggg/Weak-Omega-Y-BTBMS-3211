import R5ZSiteRun
import R5ZCantorLiftNext
import R5ZLowEndpoint
/-! Compare the native orders of the proven intervals. The last conversion
    uses the independent closed segment through the TBMS endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Cantor.Queries.LiftRun
open R5Translator (EqualRank)
open Weak (Word)
open BTBMS (Forest)
open OneY.PairPTO (epsilonAbove_le)

theorem edge_lt {s t : Word} {b c : Forest} (p : EqualRank s b) (q : EqualRank t c)
    (h : s < t) : Y.score s < Y.score t := by
  obtain ⟨x,_,rfl,_⟩ := p
  obtain ⟨z,_,rfl,_⟩ := q
  rw [y_score,y_score,R5Global.less]
  exact h

theorem bounds : Small.limit < Seven.bound ∧ Seven.bound < R5ZSiteTwo.bound ∧
    R5ZSiteTwo.bound < nextBound ∧ nextBound ≤ R5ZSiteRun.bound ∧
    R5ZSiteRun.bound < R5ZSiteRun.Plus.bound ∧ R5ZSiteRun.Plus.bound < Y.score R5Z.Base.last := by
  exact ⟨Seven.wider,edge_lt Seven.edge R5ZSiteTwo.edge (by decide),above_third,
    epsilonAbove_le (edge_lt R5ZSiteTwo.edge R5ZSiteRun.edge (by decide)) R5ZSiteRun.edge_fixed,
    edge_lt R5ZSiteRun.edge R5ZSiteRun.Plus.edge (by decide),
    edge_lt R5ZSiteRun.Plus.edge R5Z.Base.mark (by decide)⟩

theorem same_as_low (r : Heads.Forward) {x : Word} {z : Forest}
    (h : x < R5ZSiteRun.Plus.endY) :
    Heads.fromY (toB r) x = some z ↔ R5Low.run.toOrdinary x = some z := by
  rw [R5ZSiteRun.Plus.graph r _ _ h,R5Z.Base.interval,and_iff_left]
  exact (h.trans (show R5ZSiteRun.Plus.endY < R5Z.Base.last by decide)).le
end R5Z.Cantor.Queries.LiftRun
