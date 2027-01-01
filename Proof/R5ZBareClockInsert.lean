import R5ZBareClockBarrier
/-! 逐次插入实际受检验的自然数。只要求新旧列间的下层正分及已经落座的列在准备后仍在原像处。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZBareClock
open OneY.PairPTO Ordinal
open Ribbon (Matches)
noncomputable section
attribute [local instance] wo

/-- k 是已经检查的原码数，w 是当前宽度。未通过的原码没有配列义务。 -/
structure Test (g : domain) (m : ℕ) (go : ℕ → Prop) where
  ok : ℕ → ℕ → Scores → (ℕ → ℕ) → Prop
  empty : ∃ p, ok 0 m first p
  slot : ∀ ⦃k w D p⦄, ok k w D p → ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → p i.val < w
  pair : ∀ ⦃k w D p⦄, ok k w D p → ∀ i j : domain, i.val < k → (j = g ∨ j.val < k ∧ lt j g) → lt i j →
    p i.val < p j.val ∧ 0 < D 0 (p i.val) (p j.val)
  more : ∀ ⦃k w D p⦄, ok k w D p → go k → ∃ v E q e, Scores.Prepare 2 w D v E e ∧ ok (k+1) v E q ∧
    ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → q i.val = e (p i.val)

abbrev Insert (g : domain) (m : ℕ) := Test g m (fun _ => True)

namespace Test
variable {g : domain} {m k w : ℕ} {D F : Scores} {p : ℕ → ℕ} (B : Insert g m)

theorem later (h : B.ok k w D p) {s : ℕ} (l : k ≤ s) :
    ∃ v E q e, Scores.Prepare 2 w D v E e ∧ B.ok s v E q ∧
    ∀ i : domain, (i = g ∨ i.val < k ∧ lt i g) → q i.val = e (p i.val) := by
  induction l with
  | refl => exact ⟨_,_,_,_,.refl,h,fun _ _ => rfl⟩
  | step l ih =>
    obtain ⟨v,E,q,e,d,t,a⟩ := ih
    obtain ⟨u,G,r,f,b,c,z⟩ := B.more t trivial
    exact ⟨_,_,_,_,d.trans b,c,fun i h => by
      rw [z i (h.imp_right (fun t => ⟨t.1.trans_le l,t.2⟩)),a i h];rfl⟩

def At (x : domain) (b : ℕ × Scores) := ∃ k w D p, b.1 = w+1 ∧ B.ok k w D p ∧
  Matches w D b.2 ∧ (x = g ∨ x.val < k ∧ lt x g) ∧ 0 < b.2 0 (p x.val) w

theorem initial : B.At g (startAt (m+1)) := by
  obtain ⟨p,h⟩ := B.empty
  exact ⟨_,_,_,_,rfl,h,fun _ _ _ _ _ => rfl,.inl rfl,Nat.succ_pos _⟩

theorem next {x y : domain} {b : ℕ × Scores} (h : B.At x b) (l : lt y x) :
    ∃ a, R 2 a b ∧ B.At y a := by
  obtain ⟨k,w,D,p,e,t,s,xk,rail⟩ := h
  let z := max k (y.val+1)
  have lk : k ≤ z := le_max_left _ _
  have ly : y.val < z := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have yg : lt y g := xk.elim (fun e => e ▸ l) (fun t => _root_.trans l t.2)
  obtain ⟨v,E,q,f,d,ok,u⟩ := B.later t lk
  obtain ⟨G,step,same⟩ := s.replay d
  have seen := xk.imp_right (fun a => And.intro (a.1.trans_le lk) a.2)
  have xv := B.slot ok x seen
  obtain ⟨yx,paid⟩ := B.pair ok y x ly seen l
  have last : f w = v := step.last (Nat.succ_pos _)
  have pay : 0+1 ≤ G 0 (q x.val) v := by
    rw [u _ xk,←last]; exact rail.trans_le (step.ge (B.slot t x xk).le)
  have r := Scores.Prepare.one xv (Nat.lt_succ_self v) (by decide : 0 < 2) pay
  let H := Scores.copy G (q x.val) v 0 0
  have d' : Scores.Round 2 (w+1) b.2 (v+1) H := step.before_round ⟨_,_,_,r,by omega,rfl⟩
  refine ⟨(v+1,H),show Scores.Round 2 b.1 b.2 _ _ from e.symm ▸ d',_,_,_,_,rfl,ok,?_,.inr ⟨ly,yg⟩,?_⟩
  · exact fun _ _ _ a b => (same _ _ _ a b).trans (Score.copy_internal b).symm
  rw [same 0 _ _ yx.le xv] at paid
  have a := Score.copy_old (D:=G 0) (k:=0) (j:=0) (i:=0) xv yx.le
  rw [Price.old_of_lt yx,Price.old_cut xv,Score.updated_frozen yx] at a
  exact paid.trans_eq a.symm

theorem height {x : domain} {b : ℕ × Scores} (a : Acc (R 2) b) (h : B.At x b) :
    typein lt x ≤ a.rank := by
  induction a generalizing x with
  | intro b r ih =>
    apply le_of_forall_lt
    intro z l
    obtain ⟨y,rfl⟩ := typein_surj lt (l.trans (typein_lt_type _ _))
    obtain ⟨u,p,t⟩ := B.next h ((typein_lt_typein _).mp l)
    exact (ih u p t).trans_lt (Acc.rank_lt_of_rel (Acc.intro _ r) p)

include B in
theorem cost : typein lt g ≤ clock (m+1) := B.height (acc _) B.initial
end Test
end
end R5ZBareClock
