import R5ZTipDepthRun

namespace R5ZTipDepth
open R5Z.Cantor.Queries
variable {X Y : Type} (A : LiftRun X) (P : Machine X Y)

/-- 遇到第一次自返即停止。非自返的首步不使用稳定森林。 -/
def seek : ℕ → X → List X := Nat.rec (motive := fun _ => X → List X) (fun _ => [])
  fun _ prev x => if A.stable x then [x] else (children A P x).flatMap prev

def frontier (x : X) := seek A P (A.budget x + 1) x

def returns (x : X) := (inner P x).flatMap (frontier A P)

inductive First : X → X → Prop where
  | stop {x} : A.stable x = true → First x x
  | more {x h z} : A.stable x = false → h ∈ children A P x → First h z → First x z

variable {A P} {D : LiftRun Y} {H : X → Prop} {x z : X}
variable (q : Closed A D P H)
include q

theorem first_mem (v : H x) {n : ℕ} (lt : A.budget x < n) :
    z ∈ seek A P n x ↔ First A P x z := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    change z ∈ (if A.stable x then [x] else (children A P x).flatMap (seek A P n)) ↔ _
    cases t : A.stable x with
    | true =>
      simp only [if_true,List.mem_singleton]
      exact ⟨fun e => e.symm ▸ First.stop t,fun h => by cases h with
        | stop => rfl
        | more l => simp [t] at l⟩
    | false =>
      simp only [Bool.false_eq_true,if_false,List.mem_flatMap]
      constructor
      · rintro ⟨h,m,i⟩
        obtain ⟨u,k⟩ := smaller q v t m
        exact .more t m ((ih u (by omega)).mp i)
      intro i
      cases i with
      | stop k => simp [t] at k
      | more _ m l =>
        obtain ⟨u,k⟩ := smaller q v t m
        exact ⟨_,m,(ih u (by omega)).mpr l⟩

theorem first_valid (v : H x) (f : First A P x z) : H z ∧ A.stable z = true := by
  induction f with
  | stop t => exact ⟨v,t⟩
  | more _ i _ ih => exact ih (valid q v i)

theorem returns_iff (v : H x) (t : A.stable x = true) :
    z ∈ returns A P x ↔ ∃ h ∈ children A P x, First A P h z := by
  rw [returns,List.mem_flatMap,← stable t]
  exact exists_congr fun h => and_congr_right fun m => first_mem q (valid q v m) (Nat.lt_succ_self _)

omit q in
def Edge (A : LiftRun X) (P : Machine X Y) (z x : X) := z ∈ children A P x

theorem accessible (v : H x)
    (fin : ∀ z, First A P x z → Acc (Edge A P) z) : Acc (Edge A P) x := by
  induction x using (measure A.budget).wf.induction with
  | h x ih =>
    cases t : A.stable x with
    | true => exact fin _ (.stop t)
    | false =>
      constructor
      intro h i
      obtain ⟨u,k⟩ := smaller q v t i
      exact ih _ k u (fun _ a => fin _ (.more t i a))

variable [LinearOrder X]

omit q in
def check (A : LiftRun X) (P : Machine X Y) (x : X) : Bool :=
  (returns A P x).all fun z => decide (z < x)

omit q in
theorem check_iff : check A P x = true ↔ ∀ z ∈ returns A P x, z < x := by simp [check]

theorem acc (wf : WellFounded ((· < ·) : Subtype H → Subtype H → Prop))
    (test : ∀ x, H x → A.stable x = true → check A P x = true) (v : H x) : Acc (Edge A P) x := by
  suffices a : ∀ u : Subtype H, A.stable u.val = true → Acc (Edge A P) u.val by
    apply accessible q v
    intro z f
    obtain ⟨k,t⟩ := first_valid q v f
    exact a ⟨_,k⟩ t
  intro u
  induction u using wf.induction with
  | h u ih =>
    intro t
    constructor
    intro h m
    apply accessible q (valid q u.property m)
    intro z f
    obtain ⟨v',s⟩ := first_valid q (valid q u.property m) f
    exact ih ⟨z,v'⟩ ((check_iff.mp (test _ u.property t)) z
      ((returns_iff q u.property t).mpr ⟨h,m,f⟩)) s
end R5ZTipDepth
