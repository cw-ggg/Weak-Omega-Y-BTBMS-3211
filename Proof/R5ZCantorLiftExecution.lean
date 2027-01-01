import R5ZCantorLiftCriterion
import R5ZOuterFuel
/-! A common finite recursion bound for a pair of raw inputs. It may depend on the pair. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Cantor.Queries.LiftRun.Execution
open R5ZTipDepth (Port forward backward)
open R5ZOuterFuel.Native (runY runBT growY growBT)
open R5Translator (EqualRank)
open Weak (Word)
open BTBMS (Forest)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)

abbrev Correct (p : Port Word) (q : Port Forest) := Tests (forward p q) (backward q p)
variable {p : Port Word} {q : Port Forest} (k : Correct p q)
include k

theorem graph (x : Word) (y : Forest) :
    ((∃ n, runY p q n x = some y) ↔ EqualRank x y) ∧
    ((∃ n, runBT p q n y = some x) ↔ EqualRank x y) ∧
    ((∃ n, ∀ m ≥ n, runY p q m x = some y ∧ runBT p q m y = some x) ↔ EqualRank x y) := by
  have h := (criterion _ _).mp k
  exact ⟨R5ZOuterFuel.Native.graphY h x y,R5ZOuterFuel.Native.graphBT h y x,
    R5ZOuterFuel.Native.eventuallyBoth h x y⟩

theorem domainY (x : Word) : (∃ n y, runY p q n x = some y) ↔
    ∃ s : GeneratedExpr, s.val.val = x := by
  rw [← ((criterion _ _).mp k).acceptsY x,exists_comm]
  exact exists_congr fun y => ((R5ZOuterFuel.Native.approxY p q).graph x y).symm

theorem domainB (y : Forest) : (∃ n x, runBT p q n y = some x) ↔
    ∃ t : Cut, t.val.val = y := by
  rw [← ((criterion _ _).mp k).acceptsBT y,exists_comm]
  exact exists_congr fun x => ((R5ZOuterFuel.Native.approxBT p q).graph y x).symm

theorem ordered {x z : Word} {y w : Forest} {n m : ℕ}
    (u : runY p q n x = some y) (v : runY p q m z = some w) : x < z ↔ y < w :=
  ((criterion _ _).mp k).ordered (((R5ZOuterFuel.Native.approxY p q).graph x y).mpr ⟨n,u⟩)
    (((R5ZOuterFuel.Native.approxY p q).graph z w).mpr ⟨m,v⟩)

theorem batch (l : List (Word × Forest)) :
    (∃ n, ∀ m ≥ n, ∀ t ∈ l, runY p q m t.1 = some t.2 ∧ runBT p q m t.2 = some t.1) ↔
    ∀ t ∈ l, EqualRank t.1 t.2 := by
  constructor
  · rintro ⟨n,f⟩ t e
    exact (graph k _ _).1.mp ⟨n,(f n le_rfl _ e).1⟩
  induction l with
  | nil => exact fun _ => ⟨0,by simp⟩
  | cons x l ih =>
    intro h
    obtain ⟨m,r⟩ := ih (fun _ e => h _ (.tail _ e))
    obtain ⟨n,s⟩ := (graph k _ _).2.2.mpr (h x (.head _))
    refine ⟨max n m,fun i j t e => ?_⟩
    rcases List.mem_cons.mp e with rfl|l
    · exact s i (le_trans (le_max_left _ _) j)
    exact r i (le_trans (le_max_right _ _) j) _ l
end R5Z.Cantor.Queries.LiftRun.Execution
