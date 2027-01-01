import R5ZFrontAcrossJoin

/-! 两向均以原生的升层和反装运算实例化。 -/
namespace R5ZFrontAcross
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (Cut)
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)
open Named (Books)
set_option maxHeartbeats 2400000
variable {h : Option Word} {k : Option Forest} {n : ℕ} {U : Word → Prop} {V : Forest → Prop}

theorem sourceY (c : Cut yRun yFace U h) : Source yRun yFace Y R5ZYFirst.Native U h :=
  ⟨rulesY,R5ZLiftJointY.renameTree,fun _ => List.not_lt_nil _,R5ZTipDescent.weak,
    R5ZTipDepth.crownY,wellY,c⟩

theorem sourceB (c : Cut bRun bFace V k) : Source bRun bFace B R5ZSupportBT.Supplied V k :=
  ⟨rulesB,R5ZLiftJointBT.renameTree,fun _ => BTBMS.Closure.not_lt_empty_E5 _,R5ZTipDescent.ordinary,
    R5ZTipDepth.crownB,wellB,c⟩

theorem localY {f : Word → Option Forest}
    (seg : Segment yFace bFace (Slice yRun yFace h n) (Slice bRun bFace k n) f)
    (nat : NaturalOn yFace Y bFace B (Slice yRun yFace h n) f) :
    Local yRun bRun yFace bFace Y B R5ZYFirst.Native R5ZSupportBT.Supplied
      (Slice yRun yFace h n) (Slice bRun bFace k n) f :=
  ⟨sideY,sideB,Site.weak_empty,fun _ i => i.1.1,seg,nat⟩

theorem localB {f : Forest → Option Word}
    (seg : Segment bFace yFace (Slice bRun bFace k n) (Slice yRun yFace h n) f)
    (nat : NaturalOn bFace B yFace Y (Slice bRun bFace k n) f) :
    Local bRun yRun bFace yFace B Y R5ZSupportBT.Supplied R5ZYFirst.Native
      (Slice bRun bFace k n) (Slice yRun yFace h n) f :=
  ⟨sideB,sideY,Site.ordinary_empty,fun _ i => i.1.1,seg,nat⟩

theorem forwardY {r : Word → Option Forest} {x : Word} {b : Books Word Word} {w : List Word}
    (cut : Cut yRun yFace U h)
    (seg : Segment yFace bFace (Slice yRun yFace h n) (Slice bRun bFace k n) (toB r))
    (nat : NaturalOn yFace Y bFace B (Slice yRun yFace h n) (toB r))
    (sq : Square yRun bRun (Slice yRun yFace h n) (toB r))
    (st : yRun.Preserves bRun (Slice yRun yFace h n) (toB r))
    (l : Slice yRun yFace h (n+1) x) (j : yRun.stable x = false) (i : yRun.raise x = some (b,w)) :
    ∃ y c v, toB r x = some y ∧ bRun.Level bFace (n+1) y ∧ Tracks yFace bFace x y ∧
      bRun.stable y = false ∧ yRun.transfer bRun (toB r) b w = some (c,v) ∧
      bRun.raise y = some (c,v) ∧ ∀ z, bRun.Calls c v z → Slice bRun bFace k n z :=
  forward (r:=r) (sourceY cut) R5ZLiftJointBT.renameTree rulesB inputsY (localY seg nat) sq st l j i

theorem forwardB {r : Forest → Option Word} {x : Forest} {b : Books Forest Forest} {w : List Forest}
    (cut : Cut bRun bFace V k)
    (seg : Segment bFace yFace (Slice bRun bFace k n) (Slice yRun yFace h n) (toY r))
    (nat : NaturalOn bFace B yFace Y (Slice bRun bFace k n) (toY r))
    (sq : Square bRun yRun (Slice bRun bFace k n) (toY r))
    (st : bRun.Preserves yRun (Slice bRun bFace k n) (toY r))
    (l : Slice bRun bFace k (n+1) x) (j : bRun.stable x = false) (i : bRun.raise x = some (b,w)) :
    ∃ y c v, toY r x = some y ∧ yRun.Level yFace (n+1) y ∧ Tracks bFace yFace x y ∧
      yRun.stable y = false ∧ bRun.transfer yRun (toY r) b w = some (c,v) ∧
      yRun.raise y = some (c,v) ∧ ∀ z, yRun.Calls c v z → Slice yRun yFace h n z :=
  forward (r:=r) (sourceB cut) R5ZLiftJointY.renameTree rulesY inputsB (localB seg nat) sq st l j i
end R5ZFrontAcross
