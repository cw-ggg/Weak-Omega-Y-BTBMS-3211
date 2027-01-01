import R5ZSelfReverseMerge
/-! 逐层切成有限网格，证明任意 ω 幂对两轴混合封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfReverse.Mixed
open Ordinal
noncomputable section
variable {x y s : O}

theorem rest {a b c : O} (h : a < b+c) (p : 0 < c) : a-b < c := by
  rcases lt_or_ge a b with l|l
  · rw [Ordinal.sub_eq_zero_iff_le.mpr l.le];exact p
  rw [←add_lt_add_iff_left b,Ordinal.add_sub_cancel_of_le l];exact h

theorem edge (s : O) (n : ℕ) : s * ((n+1 : ℕ) : O) = s * (n : O) + s := by
  rw [Nat.cast_succ,←Order.succ_eq_add_one,Ordinal.mul_succ]

theorem grid (p : 0 < s) (c : ∀ {a b}, a < s → b < s → mix a b < s)
    (i j : ℕ) (h : x < s * ((i+1 : ℕ) : O)) (k : y < s * ((j+1 : ℕ) : O)) :
    mix x y < s * ((i+j+1 : ℕ) : O) := by
  induction t : i+j using Nat.strong_induction_on generalizing i j x y with
  | h d ih =>
    subst d
    rw [edge] at h k ⊢
    apply lt_of_le_of_lt (shift (u:=s * (i : O)) (v:=s * (j : O)) (z:=s * ((i+j : ℕ) : O)) ?_ ?_)
    · exact add_lt_add_right (c (rest h p) (rest k p)) _
    · intro a l b u
      cases i with
      | zero => simp at l
      | succ i =>
        rw [←edge] at k
        rw [Nat.succ_add]
        exact ih (i+j) (by omega) i j l (u.trans_lt k) rfl
    intro a l b u
    cases j with
    | zero => simp at u
    | succ j =>
      rw [←edge] at h
      exact ih (i+j) (by omega) i j (l.trans_lt h) u rfl

theorem closed (a : O) (h : x < ω ^ a) (k : y < ω ^ a) : mix x y < ω ^ a := by
  induction a using Ordinal.lt_wf.induction generalizing x y with
  | h a ih =>
    by_cases t : a = 0
    · rw [t,opow_zero] at h k ⊢
      rw [Order.lt_one_iff.mp h,Order.lt_one_iff.mp k]
      exact lt_of_le_of_lt (major (by simp) (by simp)) zero_lt_one
    obtain ⟨i,m,u,v⟩ := (Ordinal.lt_omega0_opow t).mp h
    obtain ⟨j,l,w,f⟩ := (Ordinal.lt_omega0_opow t).mp k
    let b := max i j
    have d : b < a := max_lt m l
    have p := opow_pos b omega0_pos
    have hh : x < ω ^ b * ((u+1 : ℕ) : O) := v.trans_le
      ((mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_left i j)) _).trans
        (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ u)) _))
    have kk : y < ω ^ b * ((w+1 : ℕ) : O) := f.trans_le
      ((mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_right i j)) _).trans
        (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ w)) _))
    exact (Ordinal.lt_omega0_opow t).mpr ⟨b,d,_,grid p (ih b d) u w hh kk⟩
end
end R5ZSelfReverse.Mixed
