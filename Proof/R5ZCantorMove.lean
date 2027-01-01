import R5ZCantorLabels
/-! The two directions of change(Packet,m) on its ordinary value.
Each side uses the same natural numbers for the same finite epsilon indices. -/
set_option autoImplicit false
namespace R5Z.Cantor.Small
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Succeeds EqualRank)
open BTBMS (Forest)
open Weak (Word)
open Roots (raw)
variable {t u : Label} {x : GeneratedExpr} {y : Cut}

theorem unique (h : Normal score t.term) (k : Normal score u.term) :
    t.term = u.term ↔ val score t.term = val score u.term :=
  ⟨congrArg _,Normal.unique (fun _ _ _ e => increase.injective e) h k⟩

theorem equal_iff (a : labelsY (raw x) = some t) (b : labelsB y.val.val = some u) :
    t.term = u.term ↔ rho x = R y := by
  obtain ⟨p,q⟩ := numericalY a
  obtain ⟨k,l⟩ := numericalB b
  rw [unique p k,q,l]

theorem label_lt (a : labelsY (raw x) = some t) (b : labelsB y.val.val = some u) :
    before (fun i j => decide (i < j)) t u = true ↔ rho x < R y := by
  have q : Accurate score (fun i j => decide (i < j)) := fun _ _ _ _ => by
    rw [decide_eq_true_eq,increase.lt_iff_lt]
  obtain ⟨p,h⟩ := numericalY a
  obtain ⟨k,l⟩ := numericalB b
  rw [before_iff q p k,h,l]

theorem recoverY (a : labelsY (raw x) = some t) : buildY t = some (raw x) := by
  obtain ⟨h,v⟩ := numericalY a
  obtain ⟨y,g,r,_⟩ := builtY h
  rwa [show x = y from Y.unique (v.symm.trans r.symm)]

theorem recoverB (a : labelsB y.val.val = some t) : buildB t = some y.val.val := by
  obtain ⟨h,v⟩ := numericalB a
  obtain ⟨z,g,r,_⟩ := builtB h
  rwa [show y = z from B.unique (v.symm.trans r.symm)]

theorem labelled (h : Normal score t.term) :
    ∃ w z, buildY t = some w ∧ buildB t = some z ∧ Succeeds program (w,z) := by
  obtain ⟨p,w,a,v,c,_⟩ := builtY h
  obtain ⟨q,z,b,_⟩ := builtB h
  refine ⟨_,_,w,z,R5Translator.success _ ((graph _ _).mpr ?_)⟩
  exact ⟨⟨p,q,rfl,rfl,a.trans b.symm⟩,(y_score p).trans_lt ((labelY_iff p).mp ⟨v,c⟩)⟩

theorem directY (x : GeneratedExpr) :
    (labelsY (raw x)).bind buildB = program.toOrdinary (raw x) := by
  cases e : labelsY (raw x) with
  | none =>
    symm;apply Option.eq_none_iff_forall_not_mem.mpr
    intro z h
    obtain ⟨_,r⟩ := (labelY_iff x).mpr ((intervalY x).mp ⟨z,h⟩)
    rw [e] at r;contradiction
  | some t =>
    obtain ⟨w,z,g,v,r⟩ := labelled (numericalY e).1
    rw [recoverY e] at g;obtain rfl := (Option.some.inj g).symm
    exact v.trans r.1.symm

theorem directB (y : Cut) :
    (labelsB y.val.val).bind buildY = program.toWeak y.val.val := by
  cases e : labelsB y.val.val with
  | none =>
    symm;apply Option.eq_none_iff_forall_not_mem.mpr
    intro w h
    obtain ⟨_,r⟩ := (labelB_iff y).mpr ((intervalB y).mp ⟨w,h⟩)
    rw [e] at r;contradiction
  | some t =>
    obtain ⟨w,z,g,v,r⟩ := labelled (numericalB e).1
    rw [recoverB e] at v;obtain rfl := (Option.some.inj v).symm
    exact g.trans r.2.1.symm

end R5Z.Cantor.Small
