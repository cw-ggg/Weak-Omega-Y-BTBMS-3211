import R5ZEvenLow
import R5ZEvenTermFamily
/-! The two native ranks come from independent parent tables. Combining them with
an execution theorem determines every possible output, at every budget. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZEvenBT (table)
open R5ZEvenTerm (decideY decideBT)
open R5Translator (EqualRank)
open Weak (Word)
open BTBMS (Forest)

theorem rank (k : ℕ) : EqualRank (input k) (table k) := R5ZEvenLow.all k

theorem unique {s : Word} {t : Forest} (r : EqualRank s t) (x : Word) (y : Forest) :
    (t = y ↔ EqualRank s y) ∧ (s = x ↔ EqualRank x t) :=
  ⟨⟨fun h => h ▸ r,fun h => (r.identify h).mp rfl⟩,
   ⟨fun h => h ▸ r,fun h => (r.identify h).mpr rfl⟩⟩

theorem graph (k m : ℕ) (x : Word) (y : Forest) :
    (toBT m (input k) = some y ↔ cost k ≤ m ∧ EqualRank (input k) y) ∧
    (toY m (table k) = some x ↔ cost k ≤ m ∧ EqualRank x (table k)) := by
  obtain ⟨a,b⟩ := unique (rank k) x y
  rw [(exact k m).1,(exact k m).2]
  by_cases h : cost k ≤ m
  · simp only [h,if_true,true_and,Option.some.injEq];exact ⟨a,b⟩
  simp [h]

theorem automatic (k : ℕ) (x : Word) (y : Forest) :
    (decideY (input k) = some y ↔ EqualRank (input k) y) ∧
    (decideBT (table k) = some x ↔ EqualRank x (table k)) := by
  obtain ⟨a,b⟩ := unique (rank k) x y
  rw [(R5ZEvenTerm.family k).1,(R5ZEvenTerm.family k).2.1,Option.some.injEq,Option.some.injEq]
  exact ⟨a,b⟩
end R5Z.Cantor.Queries.LiftRun.Even
