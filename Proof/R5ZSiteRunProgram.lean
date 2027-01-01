import R5ZSiteRunCut

/-! 在实际树上逐头识别。检查器无需预先将输入同上端点比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5Translator (Translation EqualRank)
open R5Z.Roots (raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Heads (Forward Backward fromY fromBT)

private theorem accepts {x : Word} {z : Forest} (h : checkY out x = some z) :
    ∃ s : GeneratedExpr, raw s = x ∧ Restricted weak Codec.words SY (raw s) := by
  unfold checkY at h
  split at h
  · next k =>
      obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp k
      exact ⟨s,rfl,requiresY (s:=s) h⟩
  contradiction

def program : Translation where
  toOrdinary := checkY out
  toWeak := checkBT out rev
  sound := by
    intro x z h
    obtain ⟨s,rfl,k⟩ := accepts h
    exact (letters.cut_graphY ycut bcut s k z).mp h
  inverse x z := by
    refine ⟨fun h => ?_,fun h => (checked.mp h).2⟩
    obtain ⟨s,rfl,k⟩ := accepts h
    obtain ⟨t,p,_,_,q⟩ := letters.cut_checkY ycut bcut s k
    obtain rfl := Option.some.inj (h.symm.trans p);exact q

theorem forward (x : Word) (z : Forest) :
    program.toOrdinary x = some z ↔ EqualRank x z ∧ x < endY := by
  constructor
  · intro h
    obtain ⟨s,rfl,k⟩ := accepts h
    exact ⟨program.sound h,(left s).mp k⟩
  rintro ⟨⟨s,t,rfl,rfl,k⟩,l⟩
  exact (letters.cut_graphY ycut bcut s ((left s).mpr l) _).mpr ⟨s,t,rfl,rfl,k⟩

theorem backward (z : Forest) (x : Word) : program.toWeak z = some x ↔ EqualRank x z ∧ z < endB := by
  rw [← program.inverse,forward]
  apply and_congr_right
  rintro ⟨s,t,rfl,rfl,k⟩
  obtain ⟨u,v,i,j,p⟩ := edge
  rw [← i,← j,← R5Global.less s u,← R5TriProbe.compare t v,k,p]

theorem acceptsY (x : Word) : (∃ z, program.toOrdinary x = some z) ↔
    (∃ s : GeneratedExpr, raw s = x) ∧ x < endY := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨s,_,e,_⟩,l⟩ := (forward _ _).mp h
    exact ⟨⟨s,e⟩,l⟩
  rintro ⟨⟨s,rfl⟩,l⟩
  obtain ⟨_,e,_⟩ := letters.cut_checkY ycut bcut s ((left s).mpr l)
  exact ⟨_,e⟩

theorem acceptsB (z : Forest) : (∃ x, program.toWeak z = some x) ↔
    (∃ t : Cut, t.val.val = z) ∧ z < endB := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨⟨_,t,_,e,_⟩,l⟩ := (backward _ _).mp h
    exact ⟨⟨t,e⟩,l⟩
  rintro ⟨⟨t,rfl⟩,l⟩
  obtain ⟨_,e,_⟩ := letters.cut_checkBT ycut bcut t ((right t).mpr l)
  exact ⟨_,e⟩

theorem native_back (t : Cut) (x : Word) :
    towardY rev t.val.val = some x ↔ program.toWeak t.val.val = some x := by
  refine ⟨fun h => ?_,fun h => (checked.mp h).1⟩
  obtain ⟨_,k,_⟩ := letters.cut_checkBT ycut bcut t (requiresB (t:=t) h)
  obtain rfl := Option.some.inj (h.symm.trans (checked.mp k).1);exact k

theorem always {f : Forward} {k : Backward} (l : ∀ n, f (y n) = some (b n))
    (r : ∀ n, k (b n) = some (y n)) {x : Word} {z : Forest} (h : program.toOrdinary x = some z) :
    fromY f x = some z ∧ fromBT f k z = some x := by
  obtain ⟨s,rfl,a⟩ := accepts h
  obtain ⟨t,e,_,i,o⟩ := (subpair l r).cut_checkY ycut bcut s a
  have q := (letters.cut_graphY ycut bcut s a _).mpr ⟨s,t,rfl,rfl,i⟩
  obtain rfl := Option.some.inj (h.symm.trans q)
  exact ⟨e,o⟩

theorem interval (r : Forward) (s : Backward) {x : Word} {z : Forest} (h : program.toOrdinary x = some z) :
    fromY (LiftRun.toB r) x = some z ∧ fromBT (LiftRun.toB r) (LiftRun.toY s) z = some x :=
  always (runY r) (runB s) h

theorem widened : program.toOrdinary R5ZSiteTwo.endY = some R5ZSiteTwo.endB ∧
    program.toWeak R5ZSiteTwo.endB = some R5ZSiteTwo.endY ∧
    program.toOrdinary endY = none ∧ program.toWeak endB = none := by
  have h := (forward _ _).mpr ⟨R5ZSiteTwo.edge,by decide⟩
  refine ⟨h,(program.inverse _ _).mp h,?_,?_⟩
  · cases e : program.toOrdinary endY with
    | none => rfl
    | some => exact (lt_irrefl _ ((forward _ _).mp e).2).elim
  cases e : program.toWeak endB with
  | none => rfl
  | some => exact (lt_irrefl _ ((backward _ _).mp e).2).elim
end R5ZSiteRun
