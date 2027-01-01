import R5ZSiteRunPlus

/-! 扩展到族外第一头的真实递归程序。严格界内可任取稳定解析器。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSiteRun.Plus
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5Translator (Translation EqualRank)
open R5Z.Roots (raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Heads (Forward Backward fromY fromBT)
open LiftRun (toB toY)

variable (r : Forward) (s : Backward)

theorem graph (x : Word) (z : Forest) (u : x < endY) : fromY (toB r) x = some z ↔ EqualRank x z := by
  have k (a : GeneratedExpr) (l : raw a < endY) :=
    (plusLetters r (fun _ => none)).cut_graphY plusY plusB a ((left a).mpr l) z
  constructor
  · intro e
    have t := e
    unfold fromY checkY at t
    split at t
    · next p =>
        obtain ⟨a,rfl⟩ := (Weak.valid_iff _).mp p
        exact (k a u).mp e
    contradiction
  rintro ⟨a,t,rfl,rfl,h⟩
  exact (k a u).mpr ⟨a,t,rfl,rfl,h⟩

theorem interval {x : Word} {z : Forest} (u : x < endY) (h : EqualRank x z) :
    fromY (toB r) x = some z ∧ fromBT (toB r) (toY s) z = some x := by
  obtain ⟨a,t,rfl,rfl,e⟩ := h
  obtain ⟨w,p,_,q,k⟩ := (plusLetters r s).cut_checkY plusY plusB a ((left a).mpr u)
  obtain rfl : w = t := B.unique (q.symm.trans e)
  exact ⟨p,k⟩

def program : Translation where
  toOrdinary x := if x < endY then fromY (toB r) x else none
  toWeak z := (fromBT (toB r) (toY s) z).filter (fun x => decide (x < endY))
  sound := by
    intro x z h
    split at h
    · exact (graph r _ _ (by assumption)).mp h
    contradiction
  inverse x z := by
    rw [Option.filter_eq_some_iff,decide_eq_true_eq]
    split
    · next u =>
        exact ⟨fun k => ⟨(interval r s u ((graph r _ _ u).mp k)).2,u⟩,fun k => (checked.mp k.1).2⟩
    next u => simp [u]

theorem forward (x : Word) (z : Forest) :
    (program r s).toOrdinary x = some z ↔ EqualRank x z ∧ x < endY := by
  change (if x < endY then fromY (toB r) x else none) = some z ↔ _
  split
  · next u => rw [graph r _ _ u,and_iff_left u]
  next u => simp [u]

theorem backward (z : Forest) (x : Word) :
    (program r s).toWeak z = some x ↔ EqualRank x z ∧ z < endB := by
  rw [← (program r s).inverse,forward]
  apply and_congr_right
  rintro ⟨a,t,rfl,rfl,k⟩
  obtain ⟨u,v,i,j,p⟩ := edge
  rw [← i,← j,← R5Global.less a u,← R5TriProbe.compare t v,k,p]

theorem acceptsY (x : Word) : (∃ z, (program r s).toOrdinary x = some z) ↔
    (∃ a : GeneratedExpr, raw a = x) ∧ x < endY := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨a,_,e,_⟩,l⟩ := (forward r s _ _).mp h
    exact ⟨⟨a,e⟩,l⟩
  rintro ⟨⟨a,rfl⟩,l⟩
  obtain ⟨t,_,_,q,_⟩ := (plusLetters r s).cut_checkY plusY plusB a ((left a).mpr l)
  exact ⟨_,(forward r s _ _).mpr ⟨⟨a,t,rfl,rfl,q⟩,l⟩⟩

theorem acceptsB (z : Forest) : (∃ x, (program r s).toWeak z = some x) ↔
    (∃ t : Cut, t.val.val = z) ∧ z < endB := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨⟨_,t,_,e,_⟩,l⟩ := (backward r s _ _).mp h
    exact ⟨⟨t,e⟩,l⟩
  rintro ⟨⟨t,rfl⟩,l⟩
  obtain ⟨a,_,_,q,_⟩ := (plusLetters r s).cut_checkBT plusY plusB t ((right t).mpr l)
  exact ⟨_,(backward r s _ _).mpr ⟨⟨a,t,rfl,rfl,q⟩,l⟩⟩

theorem frontier : R5ZZoneYRun.RealHead stopY ∧ R5ZZoneBTRun.RealHead stopB ∧
    nextY < stopY ∧ stopY < [4,8] ∧ nextB < stopB := by
  exact ⟨⟨R5ZYFirst.native_iff.mp native,[7,8,7],rfl,by intro x i;simp at i;omega⟩,
    ⟨supplied,by decide,by decide⟩,by decide,by decide,by decide +kernel⟩

theorem widened : (program r s).toOrdinary R5ZSiteRun.endY = some R5ZSiteRun.endB ∧
    (program r s).toWeak R5ZSiteRun.endB = some R5ZSiteRun.endY ∧
    (program r s).toOrdinary endY = none ∧ (program r s).toWeak endB = none := by
  have h := (forward r s _ _).mpr ⟨R5ZSiteRun.edge,by decide⟩
  refine ⟨h,((program r s).inverse _ _).mp h,?_,?_⟩
  · cases e : (program r s).toOrdinary endY with
    | none => rfl
    | some => exact (lt_irrefl _ ((forward r s _ _).mp e).2).elim
  cases e : (program r s).toWeak endB with
  | none => rfl
  | some => exact (lt_irrefl _ ((backward r s _ _).mp e).2).elim
end R5ZSiteRun.Plus
