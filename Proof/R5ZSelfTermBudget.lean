import R5ZSelfTermInitial

namespace R5ZSelfTerm
open R5ZTipDepth R5ZHeadWF R5Z.Cantor R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open Weak (Word)
open BTBMS (Forest)
open R5ZFullTerm (depthY depthB)
set_option maxHeartbeats 2100000

open R5ZTowerTerm (coverReal solvedReal covered)
variable {n : ℕ}

theorem stableY (x : Word) (s : yRun.stable x = true) : enough yRun YMachine 2 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  intro z i
  rw [callsY i]
  rfl

theorem stableB (x : Forest) (s : bRun.stable x = true) : enough bRun BMachine 1 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  exact fun _ i => (callsB i).elim

theorem enoughY {x : Word} (v : yFace.real x) : enough yRun YMachine (depthY x) x = true :=
  coverReal LiftRun.weak_declines stableY v

theorem enoughB {x : Forest} (v : bFace.real x) : enough bRun BMachine (depthB x) x = true :=
  coverReal LiftRun.ordinary stableB v

theorem realY : Solved yRun bRun YMachine yFace.real := by
  apply solvedReal LiftRun.weak_declines stableY
  intro _ _ _ _ i
  rw [callsY i]; exact R5ZStableScanY.small_head.1

theorem realB : Solved bRun yRun BMachine bFace.real :=
  solvedReal LiftRun.ordinary stableB fun _ _ _ _ i => (callsB i).elim

theorem evalY {x : Word} (v : yFace.real x) (l : depthY x ≤ n) :
    eval yRun bRun YMachine n x = some (limit yRun bRun YMachine x) := covered (more (enoughY v) l)

theorem evalB {x : Forest} (v : bFace.real x) (l : depthB x ≤ n) :
    eval bRun yRun BMachine n x = some (limit bRun yRun BMachine x) := covered (more (enoughB v) l)

def headY (x : Word) := eval yRun bRun YMachine (depthY x) x
def headB (x : Forest) := eval bRun yRun BMachine (depthB x) x

/-- 稳定入口的覆盖深度在无回调时恰为一，有回调时恰为二。 -/
theorem exactY {x : Word} (s : yRun.stable x = true) :
    enough yRun YMachine n x = true ↔ (if inner YMachine x = [] then 1 else 2) ≤ n := by
  match n with
  | 0 => change false = true ↔ _; split <;> decide
  | 1 =>
    rw [enough_succ,stable s]
    split
    · next h => simp [h]
    next h =>
      refine iff_of_false (fun q => h (List.eq_nil_iff_forall_not_mem.mpr ?_)) (by decide)
      intro z i
      have := q z i
      contradiction
  | n+2 => exact iff_of_true (more (stableY x s) (by omega)) (by split <;> omega)

theorem exactB {x : Forest} (s : bRun.stable x = true) :
    enough bRun BMachine n x = true ↔ 1 ≤ n := by
  cases n with
  | zero => exact iff_of_false (by intro h;contradiction) (by decide)
  | succ n => exact iff_of_true (more (stableB x s) (by omega)) (by omega)

variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z} {x : X}

theorem eval_reject : eval A D P n x = some none ↔
    enough A P n x = true ∧ ∀ m, run A D P m x = none := by
  have l : limit A D P x = none ↔ ∀ m, run A D P m x = none := by
    simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def,success]
    exact ⟨fun h m z e => h z ⟨m,e⟩,fun h z ⟨m,e⟩ => h m z e⟩
  rw [←l]
  cases e : enough A P n x with
  | true => rw [covered e];simp
  | false => simp [eval,e]
end R5ZSelfTerm
