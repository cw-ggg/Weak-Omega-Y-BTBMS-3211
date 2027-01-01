import R5ZSelfReverseShuffle
/-! 无穷多对可以由不同坐标负责严格下降。未被选中的坐标完全自由。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSelfReverse.Mixed
open Ordinal
noncomputable section
variable {m : ℕ} {A : Type} {r : A → A → Prop} [IsWellOrder A r]

theorem product (f : A → Fin m → O) (b : Fin m → O) (p : ∀ x i, f x i < b i)
    (h : ∀ x y, r x y → ∃ i, f x i < f y i) : type r ≤ ω ^ cost b := by
  induction e : cost b using Ordinal.lt_wf.induction generalizing A b with
  | h a ih =>
    apply le_of_forall_lt
    intro o t
    obtain ⟨x,rfl⟩ := typein_surj r t
    rw [←type_subrel]
    let D := {y // r y x}
    let P (i : Fin m) (y : D) := f y.val i < f x i
    apply shuffle P (fun y => h y.val x y.property)
    intro i
    let g := Function.update b i (f x i)
    have l : cost g < a := by
      rw [←e];apply strict
      · intro j;by_cases u : j = i
        · subst j;simpa [g] using (p x i).le
        simp [g,u]
      exact ⟨i,by simpa [g] using p x i⟩
    apply lt_of_le_of_lt _ ((opow_lt_opow_iff_right one_lt_omega0).mpr l)
    apply ih _ l (fun y j => f y.val.val j) g _ _ rfl
    · intro y j;by_cases u : j = i
      · subst j;rw [show g i = f x i from Function.update_self ..];exact y.property
      rw [show g j = b j from Function.update_of_ne u ..];exact p _ _
    intro y z w;exact h _ _ w
end
end R5ZSelfReverse.Mixed
