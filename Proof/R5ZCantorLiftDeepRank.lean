import R5ZCantorLiftDeepRun
/-! Native parent tables calibrate the nested family. Each endpoint can be
held fixed while the other ranges over every raw input. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZEvenBody (table)
open R5Translator (EqualRank)
open R5ZTipStruct (Ext)
open Weak (Word)
open BTBMS (Forest)

theorem rank (k : ℕ) : EqualRank (input k) (table k) := R5ZNestRank.all k

theorem graph (k m : ℕ) (x : Word) (y : Forest) :
    (toOrdinary m (input k) = some y ↔ budget k ≤ m ∧ EqualRank (input k) y) ∧
    (toWeak m (table k) = some x ↔ budget k ≤ m ∧ EqualRank x (table k)) := by
  obtain ⟨a,b⟩ := Even.unique (rank k) x y
  rw [(exact k m).1,(exact k m).2]
  by_cases h : budget k ≤ m
  · simp only [h,if_true,true_and,Option.some.injEq];exact ⟨a,b⟩
  simp [h]

theorem both (k n : ℕ) : toOrdinary (n+3) (input k) = some (table k) ∧
    toWeak (n+3) (table k) = some (input k) := success k _ (by unfold budget Even.cost;split <;> omega)

theorem strict : StrictMono input := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact List.Lex.cons (.cons (.cons (.cons (.cons (.cons (R5ZEvenBT.longer k _))))))

theorem ordered {k j : ℕ} : input k < input j ↔ table k < table j :=
  strict.lt_iff_lt.trans R5ZEvenBody.table_strict.lt_iff_lt.symm

theorem extension (n : ℕ) : Ext (Even.toBT n) (toOrdinary n) ∧ Ext (Even.toY n) (toWeak n) ∧
    ∀ k, EqualRank (input k) (table k) ∧ toOrdinary (n+3) (input k) = some (table k) ∧
      toWeak (n+3) (table k) = some (input k) ∧
      ∀ m, Even.toBT m (input k) = none ∧ Even.toY m (table k) = none :=
  ⟨(retains n).1,(retains n).2,fun k =>
    ⟨rank k,(both k n).1,(both k n).2,fun m => ⟨R5ZNestPrior.missed k m,missed k m⟩⟩⟩
end R5Z.Cantor.Queries.LiftRun.Deep
