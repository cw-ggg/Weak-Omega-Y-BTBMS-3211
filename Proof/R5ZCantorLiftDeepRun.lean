import R5ZCantorLiftDeepRead
/-! Exact budget for one further level of nesting. The two directions make
one direct request each. That request makes all the sibling calls. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZTipDepth (inner Machine)
open R5ZEvenBody (table)
open R5Z.Cantor.Queries.LiftRun.Even (letter cost)

theorem heads {k n : ℕ} (e : cost k ≤ n) :
    R5ZTipDepth.run yRun bRun send (n+1) (letterY k) = some (letterB k) ∧
    R5ZTipDepth.run bRun yRun back (n+1) (letterB k) = some (letterY k) ∧
    inner send (letterY k) = [letter k] ∧ inner back (letterB k) = [R5ZEvenBT.head k] := by
  have a := Even.detail (P:=send) (n:=n) (R5ZNestGrid.single k).stable (target k).stable
    (readY k) (moveY e) (writeB k)
  have b := Even.detail (P:=back) (n:=n) (target k).stable (R5ZNestGrid.single k).stable
    (readB k) (moveB e) (writeY k)
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem calls (k : ℕ) : inner send (letterY k) = [letter k] ∧
    inner back (letterB k) = [R5ZEvenBT.head k] := (heads (k:=k) le_rfl).2.2

theorem lower {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
    {x u : X} {n : ℕ} (s : A.stable x = true) (i : u ∈ inner P x)
    (e : R5ZTipDepth.run A D P n u = none) : R5ZTipDepth.run A D P (n+1) x = none := by
  cases j : R5ZTipDepth.run A D P (n+1) x with
  | none => rfl
  | some v =>
    obtain ⟨z,b⟩ := R5ZTipDepth.step_domain j u (by rw [R5ZTipDepth.stable s];exact i)
    have t : none = some z := e.symm.trans b;contradiction

def budget (k : ℕ) := cost k + 1

theorem success (k m : ℕ) (e : budget k ≤ m) :
    toOrdinary m (input k) = some (table k) ∧ toWeak m (table k) = some (input k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold budget at e;omega : m ≠ 0)
  obtain ⟨a,b,_⟩ := heads (k:=k) (n:=n) (by unfold budget at e;omega)
  exact Full.raw (R5ZNestGrid.single k) (target k) a b

theorem short (k m : ℕ) (e : ¬ budget k ≤ m) :
    toOrdinary m (input k) = none ∧ toWeak m (table k) = none := by
  apply And.intro (R5ZNestPrior.missingY (g:=R5ZTipDepth.run yRun bRun send m) (R5ZNestGrid.single k) ?_)
    (missingB (R5ZTipDepth.run yRun bRun send m) (j:=R5ZTipDepth.run bRun yRun back m) ?_)
  · cases m with
    | zero => rfl
    | succ n =>
      exact lower (R5ZNestGrid.single k).stable (by rw [(calls k).1];exact List.mem_singleton_self _)
        ((children k n).1.trans (if_neg (by unfold budget at e;omega)))
  cases m with
  | zero => rfl
  | succ n =>
    exact lower (target k).stable (by rw [(calls k).2];exact List.mem_singleton_self _)
      ((children k n).2.trans (if_neg (by unfold budget at e;omega)))

theorem exact (k m : ℕ) :
    toOrdinary m (input k) = (if budget k ≤ m then some (table k) else none) ∧
    toWeak m (table k) = (if budget k ≤ m then some (input k) else none) := by
  split
  · next e => exact success k m e
  next e => exact short k m e
end R5Z.Cantor.Queries.LiftRun.Deep
