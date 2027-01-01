import R5ZCantorLiftFrontierIssue
/-! A bounded diagnostic run. The first successful evaluation of all scanned
calls settles the parent even on failure. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit inner success)
open R5ZTipStruct (resolveTrees)
variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
  {x : X} {y : Z} {n : ℕ} {l : Trees X} {r : Trees Z}

def ready (A : LiftRun X) (D : LiftRun Z) (P : Machine X Z) (n : ℕ) (x : X) : Bool :=
  (inner P x).all fun z => (R5ZTipDepth.run A D P n z).isSome

def probe (A : LiftRun X) (D : LiftRun Z) (P : Machine X Z) (n : ℕ) (x : X) : Option (Option Z) :=
  if ready A D P n x then some (R5ZTipDepth.run A D P (n+1) x) else none

theorem ready_iff : ready A D P n x = true ↔
    ∀ z ∈ inner P x, ∃ y, R5ZTipDepth.run A D P n z = some y := by
  simp only [ready,List.all_eq_true,Option.isSome_iff_exists]

theorem agree (e : ready A D P n x = true) :
    R5ZTipDepth.Agree (R5ZTipDepth.run A D P n) (limit A D P) (inner P x) := by
  intro z i
  obtain ⟨y,d⟩ := ready_iff.mp e z i
  exact d.trans (success.mpr ⟨n,d⟩).symm

theorem settled (s : A.stable x = true) (e : ready A D P n x = true) :
    R5ZTipDepth.run A D P (n+1) x = limit A D P x := by
  refine Eq.trans ?_ R5ZTipDepth.equation.symm
  apply R5ZTipDepth.step_eq
  rw [R5ZTipDepth.stable s]
  exact agree e

theorem verdict {w : Option Z} (s : A.stable x = true) :
    probe A D P n x = some w ↔ ready A D P n x = true ∧ limit A D P x = w := by
  by_cases h : ready A D P n x = true
  · simp [probe,h,settled s h]
  simp [probe,h]

theorem probe_yes (s : A.stable x = true) : probe A D P n x = some (some y) ↔
    R5ZTipDepth.run A D P (n+1) x = some y := by
  unfold probe
  split
  · exact Option.some.injEq _ _ |>.to_iff
  rename_i h
  refine ⟨fun e => (by cases e),fun e => False.elim (h (ready_iff.mpr ?_))⟩
  intro z i
  rw [← R5ZTipDepth.stable s] at i
  exact R5ZTipDepth.step_domain e z i

theorem probe_no (s : A.stable x = true) : probe A D P n x = some none ↔
    ready A D P n x = true ∧ ∀ m, R5ZTipDepth.run A D P m x = none := by
  rw [verdict s]
  apply and_congr_right
  intro _
  constructor
  · intro e m
    cases r : R5ZTipDepth.run A D P m x with
    | none => rfl
    | some y => have q := e.symm.trans (success.mpr ⟨m,r⟩);cases q
  intro e
  cases k : limit A D P x with
  | none => rfl
  | some y => obtain ⟨m,r⟩ := success.mp k;have q := (e m).symm.trans r;cases q

theorem available_probe [LinearOrder X] [LinearOrder Z] {F : Face X} {G : Face Z}
    {Q : Machine Z X} {V : Z → Prop} (s : A.stable x = true)
    (a : Available A D F G P Q V (inner P x)) :
    ∃ n, ∀ m ≥ n, probe A D P m x = some (limit A D P x) := by
  obtain ⟨n,d⟩ := a
  refine ⟨n,fun m g => (verdict s).mpr ⟨ready_iff.mpr ?_,rfl⟩⟩
  intro z i
  obtain ⟨b,_,_,_,j,_⟩ := d m g z i
  exact ⟨b,j⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
