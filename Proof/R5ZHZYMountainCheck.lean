import R5ZHZYMountain
import R5ZHZYMountainSmall
/-! 实际可达接缝反例。若把 q ≤ c 用到所有低要求，则会漏掉 d₁。 -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace R5ZHZYMountain.Check
open OneY.Numeric OneY.Normalization OneY.PairPTO.Native

abbrev short := Small.seven

theorem address : (power 2 2).values = [1,3,9] ∧
    (expand (power 2 2) 1).values = [1,3,8] ∧ expand (expand (power 2 2) 1) 1 = short := by
  refine ⟨by decide +kernel,by decide +kernel,ZeroY.Expr.ext ?_⟩
  decide +kernel

theorem bad : Bad short ⟨1,0,0⟩ := Small.bad

theorem earlier : need short 1 0 1 2 = dyn 0 1 ∧ need short 1 1 0 2 = high 1 0 ∧
    dyn 0 1 < high 1 0 := by
  have eq : root short 0 1 2 = 1 := by decide +kernel
  exact ⟨by unfold need;rw [eq];rfl,rfl,low (by decide) _ _⟩

theorem survives : Edge short 0 1 2 1 ∧ (expand short 1).values = [1,3,6,12] ∧
    Edge (expand short 1) 0 1 2 1 ∧ root (expand short 1) 0 1 2 = 1 ∧
    ¬ root (expand short 1) 0 1 2 ≤ (⟨1,0,0⟩ : RootAddress).column := by decide +kernel
end R5ZHZYMountain.Check
