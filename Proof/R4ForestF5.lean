import BTBMS.Plan.U2

/-! Uniform F5, with the executable operation and the paper's partial operation. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan BTBMS.Closure

/-- At any index at or above the length bound only deletion can hit the target exactly. -/
theorem uniform {B E : Forest} (std : IsStd B) (src : InL E) (lt : B < E)
    {n : Nat} (hn : mu B + 1 ≤ n) :
    ∃ Y, expand E n = some Y ∧ B ≤ Y ∧ Y < E ∧ (E.cols.getLast? ≠ some [] → B < Y) := by
  have ne : E ≠ Tree.empty := by rintro rfl; exact not_lt_empty_E5 B lt
  by_cases last : E.cols.getLast? = some []
  · obtain ⟨k, Y, hY, le, dec⟩ := cofinal std src lt
    have del := (stepKind_deletion_iff E).2 last
    exact ⟨Y, (expand_deletion del n).trans ((expand_deletion del k).symm.trans hY),
      le, dec, fun h => False.elim (h last)⟩
  obtain ⟨k, X, _, hk, hX, lo⟩ := cofinal_bound std src lt last
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp (expand_isSome src.1 src.2.1 src.2.2.2.1 src.2.2.2.2 n)
  have strict : B < Y := by
    rcases (hk.trans hn).eq_or_lt with rfl | kn
    · rwa [← Option.some.inj (hX.symm.trans hY)]
    exact lt_trans lo (expand_strictMono src last ne kn hX hY)
  exact ⟨Y, hY, strict.le, expand_lt ne src.1 src.2.1 hY, fun _ => strict⟩

/-- The default branch is unreachable under `cover`'s hypotheses. -/
def advance (E B : Forest) : Forest := (expand E (mu B + 1)).getD Tree.empty

theorem cover {B E : Forest} (std : IsStd B) (src : InL E) (lt : B < E) :
    expand E (mu B + 1) = some (advance E B) ∧
    paperOp E (mu B + 1) = some (advance E B) ∧
    B ≤ advance E B ∧ advance E B < E ∧ (E.cols.getLast? ≠ some [] → B < advance E B) := by
  have ne : E ≠ Tree.empty := by rintro rfl; exact not_lt_empty_E5 B lt
  obtain ⟨Y, hY, ge, dec, strict⟩ := uniform std src lt le_rfl
  have eq : advance E B = Y := by simp only [advance, hY, Option.getD_some]
  rw [eq, ← expand_eq_paperOp ne src.1 src.2.1]
  exact ⟨hY, hY, ge, dec, strict⟩

/-- Start at a cap and read only the targets from position one onward. -/
def liftChain (A : Forest) (x : Nat → Forest) : Nat → Forest
  | 0 => A
  | j+1 => advance (liftChain A x j) (x (j+1))

def indices (x : Nat → Forest) : Nat → List Nat
  | 0 => []
  | j+1 => indices x j ++ [mu (x (j+1)) + 1]

theorem lift_prefix {A : Forest} {x : Nat → Forest} (src : InL A) (start : x 0 ≤ A)
    (j : Nat) (std : ∀ i, i < j → IsStd (x (i+1))) (dec : ∀ i, i < j → x (i+1) < x i) :
    InL (liftChain A x j) ∧ x j ≤ liftChain A x j ∧
    (indices x j).length = j ∧ (indices x j).foldlM paperOp A = some (liftChain A x j) ∧
    (IsStd A → IsStd (liftChain A x j)) := by
  induction j with
  | zero => exact ⟨src, start, rfl, rfl, id⟩
  | succ j ih =>
    obtain ⟨hL, le, len, run, gen⟩ := ih (fun i h => std i (Nat.lt_succ_of_lt h))
      (fun i h => dec i (Nat.lt_succ_of_lt h))
    obtain ⟨step, op, le', _, _⟩ := cover (std j j.lt_succ_self) hL
      (lt_of_lt_of_le (dec j j.lt_succ_self) le)
    refine ⟨inL_expand hL step, le', ?_, ?_, fun h => IsStd.expand _ (gen h) step⟩
    · simp only [indices, List.length_append, len, List.length_singleton]
    · rw [indices, List.foldlM_append, run]
      simp [op, liftChain]

theorem lift_descent {A : Forest} {x : Nat → Forest} (src : IsStd A) (start : x 0 ≤ A)
    (std : ∀ j, IsStd (x (j+1))) (dec : ∀ j, x (j+1) < x j) (j : Nat) :
    IsStd (liftChain A x j) ∧ x j ≤ liftChain A x j ∧
    (indices x j).foldlM paperOp A = some (liftChain A x j) ∧
    expand (liftChain A x j) (mu (x (j+1)) + 1) = some (liftChain A x (j+1)) ∧
    liftChain A x (j+1) < liftChain A x j := by
  obtain ⟨hL, le, _, path, gen⟩ := lift_prefix (std_inL src) start j
    (fun i _ => std i) (fun i _ => dec i)
  obtain ⟨step, _, _, less, _⟩ := cover (std j) hL (lt_of_lt_of_le (dec j) le)
  exact ⟨gen src, le, path, step, less⟩

#print axioms uniform
#print axioms cover
#print axioms lift_prefix
#print axioms lift_descent
end R4Forest
