import R5ZCantorLiftHullAll
import R5ZCantorLiftCriterion
/-! Termination off the stable part and reflection of failed stable calls. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Hull
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P U : α → Prop} {T Q V : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

open R5ZTipDepth (Machine limit success)
variable {L : Machine α β} {K : Machine β α}

omit [LinearOrder α] [LinearOrder β] in
theorem recurs (A : LiftRun α) (D : LiftRun β) (F : Face α) (L : Machine α β) :
    Recurs A D F (limit A D L) := by
  intro x _ h
  refine R5ZTipDepth.equation.trans ?_
  unfold R5ZTipDepth.step LiftRun.step
  simp only [h,Bool.false_eq_true,if_false]

theorem necessary (a : Bridge A D F G N M S T) (r : Recurs A D F f)
    (ok : ∀ x, F.Fin x → A.stable x = true → ∀ y, f x = some y → U x)
    (p : F.Fin x) (l : A.budget x < n) (e : f x = some y) : A.Layer F U n x := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    cases t : A.stable x with
    | true => exact Layer.of_mem (ok _ p t _ e)
    | false =>
      obtain ⟨b,w,u⟩ := a.left.declines.raise _ p t
      rw [r _ p t,LiftRun.step,if_neg (by simp [t]),u,Option.bind_some,act] at e
      obtain ⟨c,h,_⟩ := Option.bind_eq_some_iff.mp e
      refine layer_succ.mpr (.inr ⟨p,t,b,w,u,?_⟩)
      intro d m
      obtain ⟨i,j⟩ := a.left.declines.drop _ p t _ _ u _ m
      obtain ⟨z,o⟩ := (a.inputs _ p _ _ u f).mp ⟨c,h⟩ _ m
      exact ih i (by omega) o

theorem exact_domain (a : Bridge A D F G N M S T)
    (t : Result A D F G (A.Hull F U) (D.Hull G V) (limit A D L) g)
    (ok : ∀ x, F.Fin x → A.stable x = true → ∀ n y, R5ZTipDepth.run A D L n x = some y → U x)
    (p : F.Fin x) : (∃ n y, R5ZTipDepth.run A D L n x = some y) ↔ A.Hull F U x := by
  constructor
  · rintro ⟨n,y,e⟩
    refine ⟨_,necessary a (recurs A D F L) ?_ p (Nat.lt_succ_self _) (success.mpr ⟨n,e⟩)⟩
    intro d v s z h
    obtain ⟨j,k⟩ := success.mp h
    exact ok _ v s _ _ k
  intro h
  obtain ⟨y,e,_⟩ := t.seg.out _ h
  obtain ⟨n,r⟩ := success.mp e
  exact ⟨n,y,r⟩

omit [LinearOrder α] [LinearOrder β] in
theorem bound (m : ℕ)
    (done : ∀ x, U x → ∃ y, R5ZTipDepth.run A D L m x = some y)
    (h : A.Layer F U n x) : R5ZTipDepth.run A D L (m+n) x = limit A D L x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨_,e⟩ := done _ h
    exact e.trans (success.mpr ⟨_,e⟩).symm
  | succ n ih =>
    rcases layer_succ.mp h with l | ⟨_,t,b,w,r,q⟩
    · obtain ⟨_,e⟩ := done _ l
      exact (R5ZTipDepth.grow (Nat.le_add_right _ _) e).trans (success.mpr ⟨_,e⟩).symm
    rw [R5ZTipDepth.equation]
    change R5ZTipDepth.step A D L (R5ZTipDepth.run A D L (m+n)) x = _
    unfold R5ZTipDepth.step step
    simp only [t,Bool.false_eq_true,if_false,r,Option.bind_some]
    exact act_eq (fun _ v => ih (q _ v))
end R5Z.Cantor.Queries.LiftRun.Hull
