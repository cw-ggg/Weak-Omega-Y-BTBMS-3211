import R5ZTowerTermInitial

namespace R5ZTowerTerm
open R5ZTipDepth R5ZHeadWF R5Z.Cantor R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open Weak (Word)
open BTBMS (Forest)
open R5ZFullTerm (depthY depthB)
set_option maxHeartbeats 2100000

variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
    {H : X → Prop} {x : X} {k n : ℕ}

/-- 截断扫描不会创造新头，故只作下降时不必先证明整树读全。 -/
theorem scan_sub (n : ℕ) (t : Named X X) : (Named.scanAt n t).1 ⊆ t.heads := by
  induction n generalizing t with
  | zero => exact List.nil_subset _
  | succ n ih =>
    cases t with
    | tail => exact List.nil_subset _
    | node h a b =>
      apply List.cons_subset_cons h
      intro z i
      exact List.mem_append.mpr ((List.mem_append.mp i).imp (fun m => ih a m) (fun m => ih b m))

theorem drop (a : A.Declines H) (v : H x) (s : A.stable x = false)
    {z : X} (i : z ∈ children A P x) : H z ∧ A.budget z < A.budget x := by
  obtain ⟨b,w,r⟩ := a.raise _ v s
  rw [raised s r] at i
  apply a.drop _ v s b w r z
  rcases List.mem_append.mp i with l|l
  · exact .inl l
  obtain ⟨d,j,h⟩ := List.mem_flatMap.mp l
  exact .inr ⟨d,j,scan_sub _ _ h⟩

theorem coverReal (a : A.Declines H) (s : ∀ z, A.stable z = true → enough A P (k+1) z = true)
    (v : H x) : enough A P (A.budget x + (k+1)) x = true := by
  induction x using (measure A.budget).wf.induction with
  | h x ih =>
    cases t : A.stable x with
    | true => exact more (s x t) (by omega)
    | false =>
      rw [← Nat.add_assoc]
      apply enough_succ.mpr
      intro z m
      obtain ⟨u,l⟩ := drop a v t m
      exact more (ih _ l u) (by omega)

theorem solvedReal (a : A.Declines H) (s : ∀ z, A.stable z = true → enough A P (k+1) z = true)
    (b : ∀ z, H z → A.stable z = true → ∀ w ∈ inner P z, H w) : Solved A D P H where
  terminates x v := by
    refine ⟨A.budget x + (k+1),fun n l => ?_⟩
    have e := more (coverReal a s v) l
    rw [eval,if_pos e,value e]
  recursive _ v := a.unique (fun _ _ => equation) v
  only f r x v := by
    have acc := finite.mp ⟨_,coverReal a s v⟩
    induction acc with
    | intro x _ ih =>
      rw [r _ v,equation (x:=x)]
      apply step_eq
      intro z i
      apply ih z i
      cases t : A.stable x with
      | false => exact (drop a v t i).1
      | true => rw [stable t] at i; exact b _ v t _ i

theorem stableY (x : Word) (s : yRun.stable x = true) : enough yRun YMachine 2 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  intro z i
  rw [callsY i]
  rfl

theorem stableB (x : Forest) (s : bRun.stable x = true) : enough bRun BMachine 1 x = true := by
  apply enough_succ.mpr
  rw [stable s]
  exact fun _ i => (callsB i).elim

theorem enoughY {x : Word} (v : yFace.real x) : enough yRun YMachine (depthY x) x = true :=
  coverReal LiftRun.weak_declines stableY v

theorem enoughB {x : Forest} (v : bFace.real x) : enough bRun BMachine (depthB x) x = true :=
  coverReal LiftRun.ordinary stableB v

theorem realY : Solved yRun bRun YMachine yFace.real := by
  apply solvedReal LiftRun.weak_declines stableY
  intro _ _ _ _ i
  rw [callsY i]; exact R5ZStableScanY.small_head.1

theorem realB : Solved bRun yRun BMachine bFace.real :=
  solvedReal LiftRun.ordinary stableB fun _ _ _ _ i => (callsB i).elim

theorem eval_iff : eval A D P n x = none ↔ enough A P n x = false := by simp [eval]

theorem covered (h : enough A P n x = true) : eval A D P n x = some (limit A D P x) := by
  rw [eval,if_pos h,value h]

theorem evalY {x : Word} (v : yFace.real x) (l : depthY x ≤ n) :
    eval yRun bRun YMachine n x = some (limit yRun bRun YMachine x) := covered (more (enoughY v) l)

theorem evalB {x : Forest} (v : bFace.real x) (l : depthB x ≤ n) :
    eval bRun yRun BMachine n x = some (limit bRun yRun BMachine x) := covered (more (enoughB v) l)

def headY (x : Word) := eval yRun bRun YMachine (depthY x) x
def headB (x : Forest) := eval bRun yRun BMachine (depthB x) x
end R5ZTowerTerm
