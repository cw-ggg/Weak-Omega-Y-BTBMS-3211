import R5ZCantorLiftBridge
/-! Close an arbitrary renaming-invariant domain of stable heads under the
    actual nonstable calls. The domain need not be an initial segment. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books)
variable {α : Type} {A : LiftRun α} {F : Face α} {N : Names α} {U : α → Prop}
variable {x : α} {n : ℕ} {b : Books α α} {w : List α}

structure Basis [LinearOrder α] (A : LiftRun α) (F : Face α) (N : Names α) (U : α → Prop) : Prop where
  stable : ∀ x, U x → A.Level F 0 x
  inv : Invariant F N U

def Layer (A : LiftRun α) (F : Face α) (U : α → Prop) : ℕ → α → Prop :=
  Nat.rec (motive:=fun _ => α → Prop) U fun _ last x => U x ∨
    (F.Fin x ∧ A.stable x = false ∧ ∃ b w, A.raise x = some (b,w) ∧
      ∀ h, A.Calls b w h → last h)

def Hull (A : LiftRun α) (F : Face α) (U : α → Prop) (x : α) := ∃ n, A.Layer F U n x

theorem layer_zero : A.Layer F U 0 x ↔ U x := Iff.rfl

theorem layer_succ : A.Layer F U (n+1) x ↔ U x ∨
    (F.Fin x ∧ A.stable x = false ∧ ∃ b w, A.raise x = some (b,w) ∧
      ∀ h, A.Calls b w h → A.Layer F U n h) := Iff.rfl

theorem Layer.of_mem (i : U x) : A.Layer F U n x := by
  cases n with
  | zero => exact i
  | succ => exact layer_succ.mpr (.inl i)

theorem Layer.next (i : A.Layer F U n x) : A.Layer F U (n+1) x := by
  induction n generalizing x with
  | zero => exact Layer.of_mem (layer_zero.mp i)
  | succ n ih =>
    rcases layer_succ.mp i with e|⟨v,h,c,t,j,q⟩
    · exact Layer.of_mem e
    exact layer_succ.mpr (.inr ⟨v,h,c,t,j,fun _ p => ih (q _ p)⟩)

theorem Layer.up {m : ℕ} (i : A.Layer F U n x) (l : n ≤ m) : A.Layer F U m x := by
  induction l with
  | refl => exact i
  | step _ ih => exact ih.next

theorem Layer.mem (i : A.Layer F U n x) (s : A.stable x = true) : U x := by
  cases n with
  | zero => exact i
  | succ => exact (layer_succ.mp i).resolve_right fun h => by simp [s] at h

variable [LinearOrder α]

theorem Basis.level (a : Basis A F N U) (i : A.Layer F U n x) : A.Level F n x := by
  induction n generalizing x with
  | zero => exact a.stable _ i
  | succ n ih =>
    rcases layer_succ.mp i with e|⟨v,_,c,t,j,q⟩
    · exact (a.stable _ e).up (Nat.zero_le _)
    exact level_succ.mpr ⟨v,.inr ⟨c,t,j,fun _ p => ih (q _ p)⟩⟩

theorem Basis.calls (a : Basis A F N U) (i : A.Layer F U (n+1) x)
    (s : A.stable x = false) (p : A.raise x = some (b,w)) :
    ∀ h, A.Calls b w h → A.Layer F U n h := by
  obtain ⟨_,_,_,_,e,j⟩ := (layer_succ.mp i).resolve_left (fun z => by
    have t := (level_zero.mp (a.stable _ z)).2
    simp [s] at t)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans e))
  exact j
end R5Z.Cantor.Queries.LiftRun
