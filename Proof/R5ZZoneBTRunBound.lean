import R5ZBTMaterialStandard
import R5ZCantorNativeTables

/-! 用 Nat.rec 实现有显式下降证明的递归。界限取输入的实际度量。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
variable {α β : Type} (μ : α → ℕ) (step : ∀ x : α, (∀ y : α, μ y < μ x → β) → β)

def runAt : (k : ℕ) → ∀ x : α, μ x < k → β :=
  Nat.rec (motive:=fun k => ∀ x : α, μ x < k → β)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ go x h => step x (fun y g => go y (Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ h))))

def bounded (x : α) := runAt μ step (μ x+1) x (Nat.lt_succ_self _)

theorem runAt_eq {k : ℕ} {x : α} (h : μ x < k) : runAt μ step k x h = bounded μ step x := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change step x _ = step x _
    congr 1;funext y hy
    exact (ih j (by omega) (x:=y) (by omega)).trans (ih (μ x) h hy).symm

theorem bounded_eq (x : α) : bounded μ step x = step x (fun y _ => bounded μ step y) := by
  change step x _ = _
  congr 1;funext y hy;exact runAt_eq _ _ hy
end R5ZZoneBTRun
