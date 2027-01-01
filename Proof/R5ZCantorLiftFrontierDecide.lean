import R5ZCantorLiftFrontierDescent
import R5ZRealTestBT
import R5ZRealTestY
/-! All checks here, including reality, actual support and original strict
order, are executable. The unbounded quantifier remains external. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Decide
open R5ZTipDepth (Machine Port forward backward)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)

def weakTest : Recognizer yFace := ⟨R5ZRealTestY.test,fun _ => R5ZRealTestY.iff_real⟩
def ordinaryTest : Recognizer bFace := ⟨R5ZRealTestBT.test,fun _ => R5ZRealTestBT.iff_real⟩

abbrev allowedY := live yRun weakTest
abbrev allowedB := live bRun ordinaryTest

theorem allowedY_iff (x : Word) : allowedY x = true ↔ yRun.Level yFace 0 x :=
  live_iff _ _ Codec.words_ok _

theorem allowedB_iff (y : Forest) : allowedB y = true ↔ bRun.Level bFace 0 y :=
  live_iff _ _ Codec.forests_ok _

variable (L : Machine Word Forest) (M : Machine Forest Word)

def failure := alarm weakTest ordinaryTest L M
def scan := search weakTest ordinaryTest L M
def check (i : ℕ) := inspectAt weakTest ordinaryTest L M (ask i)

theorem hit {n x y} (h : failure L M n x y = true) : ¬ Tests L M :=
  refuted weakTest ordinaryTest L M n h

theorem detected_iff (h : Reached L M) : ¬ Tests L M ↔ ∃ n x y, failure L M n x y = true :=
  detected weakTest ordinaryTest L M h

theorem scan_iff (h : Reached L M) : ¬ Tests L M ↔ ∃ k, ∀ m ≥ k, ∃ q, scan L M m = some q :=
  exhaustive weakTest ordinaryTest L M h

theorem exact : (∀ i, check L M i = true) ↔ Starts L M ∧ Tests L M :=
  inspectAll weakTest ordinaryTest

theorem correct (p : Port Word) (q : Port Forest) (s : Starts (forward p q) (backward q p)) :
    Execution.Correct p q ↔ ∀ i, check (forward p q) (backward q p) i = true := by
  rw [exact,and_iff_right s]
end R5Z.Cantor.Queries.LiftRun.Frontier.Decide
