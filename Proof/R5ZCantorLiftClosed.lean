import R5ZCantorLiftTriple
/-! Inclusion of the third endpoint, with both exact graphs for all native
    standard inputs up to its rank. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Weak (Word)
open BTBMS (Forest)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Roots (raw)
open R5Translator (EqualRank)
open R5ZSiteTwo (endY endB edge edge_fixed right_fixed)
open Heads (Forward Backward fromY fromBT)

theorem upToY (x : GeneratedExpr) (h : raw x ≤ endY) : Restricted weak Codec.words threeY (raw x) := by
  apply (restricted_iff words ycut Codec.words_ok x).mpr
  intro z f l
  apply ycut.below_eq words edge_fixed edgeY f (l.trans _)
  change OmegaY.PTO.rho x ≤ Y.score endY
  rcases h.eq_or_lt with e|e
  · rw [←e,y_score]
  rw [← y_score x]
  exact ((R5ZSiteTwo.left x).mpr e).le

theorem upToB (y : Cut) (h : y.val.val ≤ endB) :
    Restricted Queries.ordinary Codec.forests threeB y.val.val := by
  apply (restricted_iff forests bcut Codec.forests_ok y).mpr
  intro z f l
  apply bcut.below_eq forests (right_fixed edge edge_fixed) edgeB f (l.trans _)
  change R5TriProbe.R y ≤ B.score endB
  rw [← b_score y,R5ZSiteTwo.right_edge]
  rcases h.eq_or_lt with e|e
  · rw [e,R5ZSiteTwo.right_edge]
  exact ((R5ZSiteTwo.right y).mpr e).le

theorem closedY (r : Forward) (x : GeneratedExpr) (h : raw x ≤ endY) (y : Forest) :
    fromY (toB r) (raw x) = some y ↔ EqualRank (raw x) y :=
  (letters r (fun _ => none)).cut_graphY ycut bcut _ (upToY x h) y

theorem closedB (r : Forward) (s : Backward) (y : Cut) (h : y.val.val ≤ endB) (x : Word) :
    fromBT (toB r) (toY s) y.val.val = some x ↔ EqualRank x y.val.val :=
  (letters r s).cut_graphBT ycut bcut _ (upToB y h) x

theorem reaches_second_cut (r : Forward) (s : Backward) :
    fromY (toB r) endY = some endB ∧ fromBT (toB r) (toY s) endB = some endY := by
  obtain ⟨x,y,a,b,_⟩ := edge
  change raw x = endY at a
  constructor
  · have e := closedY r x a.le endB
    rw [a] at e;exact e.mpr edge
  have e := closedB r s y b.le endY
  rw [b] at e;exact e.mpr edge

theorem throughY (r : Forward) (s : Backward) (x : GeneratedExpr) (h : raw x ≤ endY) :
    ∃ y : Cut, fromY (toB r) (raw x) = some y.val.val ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ fromBT (toB r) (toY s) y.val.val = some (raw x) := by
  obtain ⟨y,e,_,i,o⟩ := (letters r s).cut_checkY ycut bcut _ (upToY x h)
  exact ⟨_,e,i,o⟩

theorem throughB (r : Forward) (s : Backward) (y : Cut) (h : y.val.val ≤ endB) :
    ∃ x : GeneratedExpr, fromBT (toB r) (toY s) y.val.val = some (raw x) ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ fromY (toB r) (raw x) = some y.val.val := by
  obtain ⟨x,e,_,i,o⟩ := (letters r s).cut_checkBT ycut bcut _ (upToB y h)
  exact ⟨_,e,i,o⟩
end R5Z.Cantor.Queries.LiftRun
