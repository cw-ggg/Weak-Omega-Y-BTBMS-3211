import R5ZFrontBoundJoint

namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open Weak (Word)
open BTBMS (Forest)
open Named (Books)
set_option maxHeartbeats 2200000

theorem iffY {x k : Word} {b : Books Word Word} {w : List Word} {f : ℕ → ℕ}
    (v : yFace.Fin x) (j : yFace.Fin k) (s : yRun.stable k = true)
    (e : yRun.raise x = some (b,w)) (r : Fresh yFace (b.old ++ yFace.q.support k) f) :
    x < k ↔ Root yRun yFace b w f k :=
  bound rulesY R5ZLiftJointY.renameTree (fun _ => List.not_lt_nil _) v j s e r

theorem iffB {x k : Forest} {b : Books Forest Forest} {w : List Forest} {f : ℕ → ℕ}
    (v : bFace.Fin x) (j : bFace.Fin k) (s : bRun.stable k = true)
    (e : bRun.raise x = some (b,w)) (r : Fresh bFace (b.old ++ bFace.q.support k) f) :
    x < k ↔ Root bRun bFace b w f k :=
  bound rulesB R5ZLiftJointBT.renameTree (fun _ => BTBMS.Closure.not_lt_empty_E5 _) v j s e r
end R5ZFrontBound
