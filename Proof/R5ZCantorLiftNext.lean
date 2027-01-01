import R5ZCantorLiftClosed
/-! An accepted epsilon point and all earlier fixed points suffice for
    every standard input below the next epsilon number. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le)
open Ordinal hiding zero
open Weak (Word)
open BTBMS (Forest)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5ZSiteTwo (endY endB edge edge_fixed right_fixed bound)
open Heads (Forward Backward fromY fromBT)
open Roots (raw)
open R5Translator (EqualRank)

theorem until_next {α : Type} [LinearOrder α] {q : Queries α} {C : Codec α} {N : Names α}
    {S T : α → Prop} {read : List α → α} {y : α} (a : q.Alphabet N S read)
    (s : SupplyCut S T) (c : C.Correct N) (f : Fixed N y) (p : ∀ d ∈ q.blocks y, T d)
    (x : N.point) (l : N.rank x < epsilonAbove (N.score y)) : Restricted q C T (N.raw x) := by
  apply (restricted_iff a s c x).mpr
  intro z v h
  apply s.below_eq a f p v
  exact le_of_not_gt fun k => (h.trans_lt l).not_ge (epsilonAbove_le k v)

noncomputable def nextBound := epsilonAbove bound

theorem above_third : Y.score endY < nextBound := epsilonAbove_lt _

theorem inY (x : GeneratedExpr) (l : OmegaY.PTO.rho x < nextBound) :
    Restricted weak Codec.words threeY (raw x) :=
  until_next words ycut Codec.words_ok edge_fixed edgeY x l

theorem inB (y : Cut) (l : R5TriProbe.R y < nextBound) :
    Restricted Queries.ordinary Codec.forests threeB y.val.val := by
  apply until_next forests bcut Codec.forests_ok (right_fixed edge edge_fixed) edgeB y
  rw [R5ZSiteTwo.right_edge];exact l

theorem nextY (r : Forward) (x : GeneratedExpr) (l : OmegaY.PTO.rho x < nextBound) (y : Forest) :
    fromY (toB r) (raw x) = some y ↔ EqualRank (raw x) y :=
  (letters r (fun _ => none)).cut_graphY ycut bcut _ (inY x l) y

theorem nextB (r : Forward) (s : Backward) (y : Cut) (l : R5TriProbe.R y < nextBound) (x : Word) :
    fromBT (toB r) (toY s) y.val.val = some x ↔ EqualRank x y.val.val :=
  (letters r s).cut_graphBT ycut bcut _ (inB y l) x

theorem roundY (r : Forward) (s : Backward) (x : GeneratedExpr) (l : OmegaY.PTO.rho x < nextBound) :
    ∃ y : Cut, fromY (toB r) (raw x) = some y.val.val ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ fromBT (toB r) (toY s) y.val.val = some (raw x) := by
  obtain ⟨y,e,_,i,o⟩ := (letters r s).cut_checkY ycut bcut _ (inY x l)
  exact ⟨_,e,i,o⟩

theorem roundB (r : Forward) (s : Backward) (y : Cut) (l : R5TriProbe.R y < nextBound) :
    ∃ x : GeneratedExpr, fromBT (toB r) (toY s) y.val.val = some (raw x) ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ fromY (toB r) (raw x) = some y.val.val := by
  obtain ⟨x,e,_,i,o⟩ := (letters r s).cut_checkBT ycut bcut _ (inB y l)
  exact ⟨_,e,i,o⟩

theorem ordered (r : Forward) {x z : GeneratedExpr} {b d : Forest}
    (l : OmegaY.PTO.rho x < nextBound) (v : OmegaY.PTO.rho z < nextBound)
    (e : fromY (toB r) (raw x) = some b) (i : fromY (toB r) (raw z) = some d) :
    raw x < raw z ↔ b < d := by
  obtain ⟨u,w,a,rfl,k⟩ := (nextY r _ l _).mp e
  obtain ⟨p,q,c,rfl,j⟩ := (nextY r _ v _).mp i
  change raw u = raw x at a
  change raw p = raw z at c
  rw [← a,← c,← R5Global.less u p,← R5TriProbe.compare w q,k,j]
end R5Z.Cantor.Queries.LiftRun
