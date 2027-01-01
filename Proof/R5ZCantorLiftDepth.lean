import R5ZCantorLiftRun
/-! The two-stage head recursion with stable terminals. No success or inverse
    condition is imposed on the terminal evaluator. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries.LiftRun
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {H : α → Prop} {x : α}
variable {f r : α → Option β} {n m : ℕ}
namespace Declines
variable (q : A.Declines H)
include q

theorem stable (D : LiftRun β) (r : α → Option β) (v : H x)
    (p : A.budget x < n) (k : A.budget x < m) : A.run D r n x = A.run D r m x := by
  induction n generalizing m x with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change A.step D r (A.run D r n) x = A.step D r (A.run D r m) x
      cases a : A.stable x with
      | true => simp only [step,a,if_true]
      | false =>
        obtain ⟨b,w,t⟩ := q.raise x v a
        simp only [step,a,Bool.false_eq_true,if_false,t,Option.bind_some]
        apply act_eq
        intro h l
        obtain ⟨u,e⟩ := q.drop _ v a _ _ t _ l
        exact ih u (by omega) (by omega)

theorem equation (D : LiftRun β) (r : α → Option β) (v : H x) :
    A.head D r x = A.step D r (A.head D r) x := by
  change A.step D r (A.run D r (A.budget x)) x = _
  cases a : A.stable x with
  | true => simp only [step,a,if_true]
  | false =>
    obtain ⟨b,w,t⟩ := q.raise x v a
    simp only [step,a,Bool.false_eq_true,if_false,t,Option.bind_some]
    apply act_eq
    intro h l
    obtain ⟨u,e⟩ := q.drop _ v a _ _ t _ l
    exact q.stable D r u e (Nat.lt_succ_self _)

theorem unique (e : ∀ a, H a → f a = A.step D r f a) (v : H x) : f x = A.head D r x := by
  induction x using (measure A.budget).wf.induction with
  | h x ih =>
    rw [e x v,q.equation D r v]
    cases a : A.stable x with
    | true => simp only [step,a,if_true]
    | false =>
      obtain ⟨b,w,t⟩ := q.raise x v a
      simp only [step,a,Bool.false_eq_true,if_false,t,Option.bind_some]
      apply act_eq
      intro h l
      obtain ⟨u,z⟩ := q.drop _ v a _ _ t _ l
      exact ih _ z u

theorem same_terminals {s : α → Option β}
    (e : ∀ h, H h → A.stable h = true → r h = s h) (v : H x) :
    A.head D r x = A.head D s x := by
  apply q.unique _ v
  intro a u
  rw [q.equation D r u]
  cases t : A.stable a with
  | true => simp only [step,t,if_true,e _ u t]
  | false => simp only [step,t,Bool.false_eq_true,if_false]
end Declines
end R5Z.Cantor.Queries.LiftRun
