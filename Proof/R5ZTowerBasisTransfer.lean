import R5ZTowerBasis
import R5ZCantorLiftHullTransfer

/-! 真实提升层上的一次预算增量和双向严格序。 -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun.TowerBasis
open Weak (Word)
open BTBMS (Forest)
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (forward backward)
open Tower (yPort bPort)

abbrev runY := R5ZTipDepth.run yRun bRun (forward yPort bPort)
abbrev runB := R5ZTipDepth.run bRun yRun (backward bPort yPort)

theorem coupled : Hull.Coupled yRun bRun yFace bFace Y B U V
    (forward yPort bPort) (backward bPort yPort) :=
  ⟨basisY,basisB,segmentY,segmentB,returnsY⟩

theorem hulls :
    Hull.Result yRun bRun yFace bFace (yRun.Hull yFace U) (bRun.Hull bFace V) f g ∧
    Hull.Result bRun yRun bFace yFace (bRun.Hull bFace V) (yRun.Hull yFace U) g f :=
  coupled.results bridgeY bridgeB

variable {x x' : Word} {d d' : Forest} {n m l : ℕ}

theorem layerY (i : yRun.Layer yFace U n x) :
    ∃ d, bRun.Layer bFace V n d ∧ Tracks yFace bFace x d ∧ yRun.stable x = bRun.stable d ∧
      ∀ l ≥ 1+n, runY l x = some d ∧ runB l d = some x :=
  coupled.run bridgeY bridgeB 1 up down i

theorem layerB (i : bRun.Layer bFace V n d) :
    ∃ x, yRun.Layer yFace U n x ∧ Tracks bFace yFace d x ∧ bRun.stable d = yRun.stable x ∧
      ∀ l ≥ 1+n, runB l d = some x ∧ runY l x = some d :=
  (coupled.flip bridgeY).run bridgeB bridgeY 1 down up i

theorem ltY (i : yRun.Hull yFace U x) (j : yRun.Hull yFace U x')
    (e : runY l x = some d) (t : runY m x' = some d') : x < x' ↔ d < d' :=
  coupled.lt bridgeY bridgeB i j e t

theorem ltB (i : bRun.Hull bFace V d) (j : bRun.Hull bFace V d')
    (e : runB l d = some x) (t : runB m d' = some x') : d < d' ↔ x < x' :=
  (coupled.flip bridgeY).lt bridgeB bridgeY i j e t
end R5Z.Cantor.Queries.LiftRun.TowerBasis
