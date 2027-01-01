import R5ZCantorLiftFrontierSegments
import R5ZCantorLiftFrontierBooks
import R5ZFrontBTGateNative
/-! Full licensed initial segments below the next two stable heads, §11.5 (11.8). -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZFrontBound (Cut J)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZTipDepth (Machine limit)
open Weak (Word)
open BTBMS (Forest)
variable {U : Word → Prop} {V : Forest → Prop} {h : Option Word} {k : Option Forest}
  {P : Machine Word Forest} {Q : Machine Forest Word}
  (p : Paired yRun bRun yFace bFace P Q U V)
  (c : Cut yRun yFace U h) (d : Cut bRun bFace V k)
include p c d

theorem layers (n : ℕ) : R5ZFrontLevel.Both yRun bRun yFace bFace h k n
    (limit yRun bRun P) (limit bRun yRun Q) :=
  R5ZFrontLevel.native_layers p c d (testsY c d) (testsB c d) n

theorem segments :
    Pair yFace bFace yFace.Fin bFace.Fin (limit yRun bRun P) (limit bRun yRun Q)
      (J yFace h) (J bFace k) ∧
    Hull.Result yRun bRun yFace bFace (J yFace h) (J bFace k) (limit yRun bRun P) (limit bRun yRun Q) ∧
    Hull.Result bRun yRun bFace yFace (J bFace k) (J yFace h) (limit bRun yRun Q) (limit yRun bRun P) ∧
    NaturalOn yFace Y bFace B (J yFace h) (limit yRun bRun P) ∧
    NaturalOn bFace B yFace Y (J bFace k) (limit bRun yRun Q) :=
  R5ZFrontLevel.native p c d (testsY c d) (testsB c d)

omit p c d

theorem pendingB {x : Word} {y : Forest}
    (f : yFace.Fin x) (s : R5ZFrontBTGate.Provisional y) (t : Tracks yFace bFace x y)
    (v : Earlier bRun bFace V y → R5ZFrontBTGate.Deferred y ∧ R5ZFrontBTGate.Window y) :
    Pending bRun bFace V y := by
  have u := (R5ZTipTails.move_indices Codec.words_ok Codec.forests_ok f.2 t).1
  exact ⟨fun a _ => R5ZFrontBTGate.frontier s.toShape u a,
    fun e => (R5ZFrontBTGate.permit_iff s u).mpr (v e)⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
