import R5ZSiteSweepRank

/-! 各层用同一对实际递归和原生检查器，界内准确接受，界外拒绝。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries
open LiftRun (toB toY)
open Heads (fromY fromBT)
open R5Translator (Translation EqualRank)
open Weak (Word)
open BTBMS (Forest)
variable {r : Heads.Forward} {s : Heads.Backward} {h x : Word} {k y : Forest}

structure Window (r : Heads.Forward) (s : Heads.Backward) (h : Word) (k : Forest) (x : Word) (y : Forest) : Prop where
  before : Seed r s h k
  after : Seed r s x y
  step : Step h k x y

theorem Ready.window (a : Ready r s h k) : ∃ x y, Window r s h k x y := by
  obtain ⟨x,y,t,j,_⟩ := a.next;exact ⟨x,y,a.seed,t.seed,j⟩

namespace Window
variable (w : Window r s h k x y)
include w

theorem graph {d : Word} (l : d < EY x) (e : Forest) : fromY (toB r) d = some e ↔ EqualRank d e := by
  have aux (a : Y.point) (u : Y.raw a < EY x) :=
    (w.step.exactY w.before w.after a e).trans (and_iff_right ((w.step.left_cut w.after a).mpr u))
  constructor
  · intro p
    have q := p
    unfold fromY checkY at q
    split at q
    · next v =>
        obtain ⟨a,rfl⟩ := (Weak.valid_iff _).mp v
        exact (aux a l).mp ⟨l,p⟩
    contradiction
  rintro ⟨a,b,rfl,rfl,t⟩
  exact ((aux a l).mpr ⟨a,b,rfl,rfl,t⟩).2

theorem inverse {d : Word} (l : d < EY x) (e : Forest) (p : EqualRank d e) :
    fromBT (toB r) (toY s) e = some d := by
  obtain ⟨u,v,rfl,rfl,j⟩ := p
  obtain ⟨b,_,_,q,f⟩ := (w.step.full w.before w.after).1 u l
  obtain rfl := B.unique (f.symm.trans j);exact q

def program (w : Window r s h k x y) : Translation where
  toOrdinary d := if d < EY x then fromY (toB r) d else none
  toWeak e := (fromBT (toB r) (toY s) e).filter (fun d => decide (d < EY x))
  sound := by
    intro d e p
    split at p
    · exact (w.graph (by assumption) _).mp p
    contradiction
  inverse d e := by
    rw [Option.filter_eq_some_iff,decide_eq_true_eq]
    split
    · next u => exact ⟨fun p => ⟨w.inverse u e ((w.graph u _).mp p),u⟩,fun p => (checked.mp p.1).2⟩
    next u => simp [u]

theorem forward (d : Word) (e : Forest) :
    w.program.toOrdinary d = some e ↔ EqualRank d e ∧ d < EY x := by
  change (if d < EY x then fromY (toB r) d else none) = some e ↔ _
  split
  · next u => rw [w.graph u,and_iff_left u]
  next u => simp [u]

theorem backward (e : Forest) (d : Word) :
    w.program.toWeak e = some d ↔ EqualRank d e ∧ e < EB y := by
  rw [← w.program.inverse,w.forward]
  apply and_congr_right
  rintro ⟨a,b,rfl,rfl,j⟩
  obtain ⟨u,v,t,i,p⟩ := w.after.equal
  rw [←t,←i,←R5Global.less a u,←R5TriProbe.compare b v,j,p]

theorem acceptsY (d : Word) : (∃ e, w.program.toOrdinary d = some e) ↔
    (∃ a : Y.point, Y.raw a = d) ∧ d < EY x := by
  constructor
  · rintro ⟨e,p⟩;obtain ⟨⟨a,_,j,_⟩,l⟩ := (w.forward _ _).mp p;exact ⟨⟨a,j⟩,l⟩
  rintro ⟨⟨a,rfl⟩,l⟩
  obtain ⟨v,_,_,_,j⟩ := (w.step.full w.before w.after).1 a l
  exact ⟨_,(w.forward _ _).mpr ⟨⟨a,v,rfl,rfl,j⟩,l⟩⟩

theorem acceptsB (e : Forest) : (∃ d, w.program.toWeak e = some d) ↔
    (∃ b : B.point, B.raw b = e) ∧ e < EB y := by
  constructor
  · rintro ⟨d,p⟩;obtain ⟨⟨_,b,_,j,_⟩,l⟩ := (w.backward _ _).mp p;exact ⟨⟨b,j⟩,l⟩
  rintro ⟨⟨b,rfl⟩,l⟩
  obtain ⟨a,_,_,_,j⟩ := (w.step.full w.before w.after).2 b l
  exact ⟨_,(w.backward _ _).mpr ⟨⟨a,b,rfl,rfl,j⟩,l⟩⟩

theorem widened : w.program.toOrdinary (EY h) = some (EB k) ∧ w.program.toWeak (EB k) = some (EY h) ∧
    w.program.toOrdinary (EY x) = none ∧ w.program.toWeak (EB y) = none := by
  have q := (w.forward _ _).mpr ⟨w.before.equal,(w.before.orderY w.after).mpr w.step.strictY⟩
  refine ⟨q,(w.program.inverse _ _).mp q,?_,?_⟩
  · cases p : w.program.toOrdinary (EY x) with
    | none => rfl
    | some => exact (lt_irrefl _ ((w.forward _ _).mp p).2).elim
  cases p : w.program.toWeak (EB y) with
  | none => rfl
  | some => exact (lt_irrefl _ ((w.backward _ _).mp p).2).elim
end Window
end R5ZSiteSweep
