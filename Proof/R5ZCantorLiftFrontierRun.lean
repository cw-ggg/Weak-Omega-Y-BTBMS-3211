import R5ZCantorLiftFrontierUnion
/-! A frontier calculation only consults a finite list of previously paired
    stable inputs. The bound used to compute their entries can vary. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {P : Machine α β}
  {x : α} {y : β}

theorem increase {u v : α → Option β} (h : ∀ z t, u z = some t → v z = some t)
    (e : R5ZTipDepth.step A D P u x = some y) : R5ZTipDepth.step A D P v x = some y := by
  refine Eq.trans (R5ZTipDepth.step_eq ?_) e
  intro z i
  obtain ⟨t,j⟩ := R5ZTipDepth.step_domain e z i
  exact (h z t j).trans j.symm

theorem lift {r : α → Option β} (h : ∀ z t, r z = some t → limit A D P z = some t)
    {n : ℕ} (e : A.run D r n x = some y) : limit A D P x = some y := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    change A.step D r (A.run D r n) x = _ at e
    cases a : A.stable x with
    | true =>
      rw [step,if_pos a,Option.filter_eq_some_iff] at e
      exact h _ _ e.1
    | false =>
      rw [R5ZTipDepth.equation]
      apply increase (u:=A.run D r n) (fun _ _ q => ih q)
      unfold R5ZTipDepth.step step
      simpa only [step,a,Bool.false_eq_true,if_false] using e

variable [LinearOrder α]

def past (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (n : ℕ) (l : List α) (z : α) :=
  if z ∈ l then R5ZTipDepth.run A D P n z else none

def propose (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (n : ℕ) (l : List α) :=
  R5ZTipDepth.step A D P (A.head D (past A D P n l))

def Trial (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (U : α → Prop) (x : α) (y : β) :=
  ∃ n l, (∀ z ∈ l, U z) ∧ propose A D P n l x = some y

theorem prior {n : ℕ} {l : List α} (e : past A D P n l x = some y) : limit A D P x = some y := by
  unfold past at e
  split at e
  · exact success.mpr ⟨n,e⟩
  contradiction

theorem Trial.sound {U : α → Prop} (a : Trial A D P U x y) : limit A D P x = some y := by
  obtain ⟨n,l,_,e⟩ := a
  rw [R5ZTipDepth.equation]
  exact increase (u:=A.head D (past A D P n l)) (fun _ _ u => lift (fun _ _ p => prior p) u) e

theorem Trial.exec {U : α → Prop} (a : Trial A D P U x y) :
    ∃ n, R5ZTipDepth.run A D P n x = some y := success.mp a.sound
end R5Z.Cantor.Queries.LiftRun.Frontier
