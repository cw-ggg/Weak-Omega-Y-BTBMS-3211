import R5ZStableBTNames

/-! 实际递归的单支预算。初始调用也占一层时取 budget d + 1。 -/
namespace R5ZStableBT
open BTBMS R5ZZoneBTRun R5ZRaisedBT R5ZRaiseDescBT
variable {d : Forest}

theorem readable : Readable := by
  intro x u _ y g
  obtain ⟨z,t,r⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans g)
  exact (read_iff r u).mp (R5ZRaiseNativeBT.interior r u)

theorem finishes (u : RealHead d) : Finishes d := terminates readable u

theorem next (u : RealHead d) (f : stable d = false) :
    ∃ xs, encode d = some xs ∧ ∀ e ∈ children d xs, RealHead e ∧ budget e < budget d := by
  obtain ⟨xs,g⟩ := R5ZRaiseNativeBT.domain.mpr u
  exact ⟨xs,g,fun _ m => drop g f (mem_children.mp m)⟩

theorem budget_path (a : ℕ → Forest) (n : ℕ) (k : ∀ i < n, Edge (a (i+1)) (a i)) :
    budget (a n) + n ≤ budget (a 0) := by rw [budget_eq,budget_eq];exact pathBound a n k

end R5ZStableBT
