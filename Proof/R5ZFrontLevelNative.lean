import R5ZFrontLevelAll
import R5ZCantorLiftFrontierStep

/-! §11.5 的原生极限函数。 h 或 k 允许取 none。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontLevel
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (Cut J)
open R5ZTipDepth (Machine limit)
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)
variable {U : Word → Prop} {V : Forest → Prop} {h : Option Word} {k : Option Forest}
  {P : Machine Word Forest} {Q : Machine Forest Word}
  (p : Frontier.Paired yRun bRun yFace bFace P Q U V)
  (c : Cut yRun yFace U h) (t : Cut bRun bFace V k)
  (left : ∀ n, Tests yRun bRun yFace bFace Y B R5ZSupportBT.Supplied h k
    (limit yRun bRun P) (limit bRun yRun Q) n)
  (right : ∀ n, Tests bRun yRun bFace yFace B Y R5ZYFirst.Native k h
    (limit bRun yRun Q) (limit yRun bRun P) n)
include c t

theorem native_next {n : ℕ} (l : Tests yRun bRun yFace bFace Y B R5ZSupportBT.Supplied h k
    (limit yRun bRun P) (limit bRun yRun Q) n)
    (r : Tests bRun yRun bFace yFace B Y R5ZYFirst.Native k h
      (limit bRun yRun Q) (limit yRun bRun P) n)
    (i : Both yRun bRun yFace bFace h k n (limit yRun bRun P) (limit bRun yRun Q)) :
    Both yRun bRun yFace bFace h k (n+1) (limit yRun bRun P) (limit bRun yRun Q) :=
  next bridgeY bridgeB wellY wellB R5ZLiftJointY.renameTree R5ZLiftJointBT.renameTree
    (fun _ => List.not_lt_nil _) (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    R5ZTipDescent.weak R5ZTipDescent.ordinary R5ZTipDepth.crownY R5ZTipDepth.crownB
    (Hull.recurs _ _ _ _) (Hull.recurs _ _ _ _) c t l r i

include p left right

theorem native_layers (n : ℕ) :
    Both yRun bRun yFace bFace h k n (limit yRun bRun P) (limit bRun yRun Q) :=
  layers bridgeY bridgeB wellY wellB R5ZLiftJointY.renameTree R5ZLiftJointBT.renameTree
    (fun _ => List.not_lt_nil _) (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    R5ZTipDescent.weak R5ZTipDescent.ordinary R5ZTipDepth.crownY R5ZTipDepth.crownB
    (Hull.recurs _ _ _ _) (Hull.recurs _ _ _ _) c t p left right n

theorem native_natural (n : ℕ) :
    NaturalOn yFace Y bFace B (Slice yRun yFace h n) (limit yRun bRun P) ∧
    NaturalOn bFace B yFace Y (Slice bRun bFace k n) (limit bRun yRun Q) :=
  natural rulesY rulesB wellY wellB (pair (native_layers p c t left right n))

theorem native :
    Frontier.Pair yFace bFace yFace.Fin bFace.Fin (limit yRun bRun P) (limit bRun yRun Q)
      (J yFace h) (J bFace k) ∧
    Hull.Result yRun bRun yFace bFace (J yFace h) (J bFace k) (limit yRun bRun P) (limit bRun yRun Q) ∧
    Hull.Result bRun yRun bFace yFace (J bFace k) (J yFace h) (limit bRun yRun Q) (limit yRun bRun P) ∧
    NaturalOn yFace Y bFace B (J yFace h) (limit yRun bRun P) ∧
    NaturalOn bFace B yFace Y (J bFace k) (limit bRun yRun Q) :=
  all rulesY rulesB wellY wellB (native_layers p c t left right)
end R5ZFrontLevel
