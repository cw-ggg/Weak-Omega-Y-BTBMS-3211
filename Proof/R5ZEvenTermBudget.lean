import R5ZEvenTermInitial

namespace R5ZEvenTerm
open R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open LiftRun.Even (weakMachine ordinaryMachine cost)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZTowerTerm (coverReal solvedReal covered)
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

section
variable {X Z : Type} {A : LiftRun X} {P : Machine X Z} {x : X} {n : ℕ}

/-- 直接内调一层即可覆盖。此条件只检查稳定入口，无须限制提升段。 -/
def Shallow (A : LiftRun X) (P : Machine X Z) : Prop :=
  ∀ x, A.stable x = true → ∀ z ∈ inner P x, enough A P 1 z = true

theorem Shallow.two (h : Shallow A P) (x : X) (s : A.stable x = true) : enough A P 2 x = true := by
  rw [enough_succ,stable s]
  exact h x s

theorem Shallow.exact (h : Shallow A P) (s : A.stable x = true) :
    enough A P n x = true ↔ cost (inner P x).length ≤ n := by
  match n with
  | 0 => change false = true ↔ _; unfold cost; split <;> decide
  | 1 =>
    rw [enough_succ,stable s,cost]
    split
    · next e => simp [List.length_eq_zero_iff.mp e]
    next e =>
      refine iff_of_false (fun v => e (List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr ?_))) (by decide)
      intro z i
      have := v z i
      contradiction
  | n+2 => exact iff_of_true (more (h.two x s) (by omega)) (by unfold cost; split <;> omega)

def depth (A : LiftRun X) (P : Machine X Z) (x : X) :=
  if A.stable x then cost (inner P x).length else A.budget x + 2

theorem Shallow.cover {H : X → Prop} (h : Shallow A P) (a : A.Declines H) (v : H x) :
    enough A P (depth A P x) x = true := by
  unfold depth
  split
  · next s => exact (h.exact s).mpr le_rfl
  exact coverReal a h.two v
end

theorem shallowY : Shallow yRun weakMachine := by
  intro _ _ z i
  rw [callsY i]
  rfl

theorem shallowB : Shallow bRun ordinaryMachine := by
  intro _ _ z i
  rw [callsB i]
  rfl

theorem stableY : ∀ x, yRun.stable x = true → enough yRun weakMachine 2 x = true := shallowY.two
theorem stableB : ∀ y, bRun.stable y = true → enough bRun ordinaryMachine 2 y = true := shallowB.two

abbrev depthY := depth yRun weakMachine
abbrev depthB := depth bRun ordinaryMachine

variable {x : Word} {y : Forest} {n : ℕ}

theorem exactY (s : yRun.stable x = true) :
    enough yRun weakMachine n x = true ↔ cost (inner weakMachine x).length ≤ n := shallowY.exact s

theorem exactB (s : bRun.stable y = true) :
    enough bRun ordinaryMachine n y = true ↔ cost (inner ordinaryMachine y).length ≤ n := shallowB.exact s

theorem enoughY (v : yFace.real x) : enough yRun weakMachine (depthY x) x = true :=
  shallowY.cover LiftRun.weak_declines v

theorem enoughB (v : bFace.real y) : enough bRun ordinaryMachine (depthB y) y = true :=
  shallowB.cover LiftRun.ordinary v

theorem realY : Solved yRun bRun weakMachine yFace.real := by
  apply solvedReal LiftRun.weak_declines stableY
  intro _ _ _ _ i
  rw [callsY i]; exact R5ZStableScanY.small_head.1

theorem realB : Solved bRun yRun ordinaryMachine bFace.real :=
  solvedReal LiftRun.ordinary stableB fun c _ _ _ i => (entryB c _ i).1.1

theorem evalY (v : yFace.real x) (l : depthY x ≤ n) :
    eval yRun bRun weakMachine n x = some (limit yRun bRun weakMachine x) :=
  covered (more (enoughY v) l)

theorem evalB (v : bFace.real y) (l : depthB y ≤ n) :
    eval bRun yRun ordinaryMachine n y = some (limit bRun yRun ordinaryMachine y) :=
  covered (more (enoughB v) l)
end R5ZEvenTerm
