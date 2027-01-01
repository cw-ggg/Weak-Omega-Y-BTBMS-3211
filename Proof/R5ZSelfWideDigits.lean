import R5ZSelfWideBands
/-! 除出普通小余数。验史码并入最低位，不增加坐标数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSelfWide
open R5ZSelfReverse (slim)
open R5TriProbe (R position)
open R5WReselectReview (Cut below)
open Ordinal
attribute [local instance] R5WEqualityWindow.orderF
noncomputable section
variable {n d : ℕ} {u v b : O}

def value (n : ℕ) : (d : ℕ) → O → (Fin d → Cut) → O
  := Nat.rec (motive:=fun d => O → (Fin d → Cut) → O) (fun b _ => b)
    (fun _ f b x => A n * f b (fun i => x i.succ) + R (x 0))

theorem value_succ (n d : ℕ) (b : O) (x : Fin (d+1) → Cut) : value n (d+1) b x =
    A n * value n d b (fun i => x i.succ) + R (x 0) := rfl

theorem represent (h : u < span n d b) :
    ∃ (t : O) (x : Fin d → Cut), t < b ∧ (∀ i, R (x i) < A n) ∧ u = value n d t x := by
  induction d generalizing u with
  | zero => exact ⟨u,Fin.elim0,h,fun i => Fin.elim0 i,rfl⟩
  | succ d ih =>
    obtain ⟨t,x,p,q,e⟩ := ih ((Ordinal.lt_mul_iff_div_lt (pos n).ne').mp h)
    have r := Ordinal.mod_lt u (pos n).ne'
    have j := r.trans ((position (slim n)).trans_lt (typein_lt_type below (slim n)))
    obtain ⟨y,f⟩ := typein_surj below j
    rw [←position] at f
    refine ⟨t,Fin.cons y x,p,?_,?_⟩
    · intro i;cases i using Fin.cases with
      | zero => rw [Fin.cons_zero];exact f.trans_lt r
      | succ i => rw [Fin.cons_succ];exact q i
    simp only [value_succ,Fin.cons_zero,Fin.cons_succ,f,←e,Ordinal.div_add_mod]

theorem monotone (n : ℕ) {x y : Fin d → Cut} (h : u ≤ v) (p : ∀ i, R (x i) ≤ R (y i)) :
    value n d u x ≤ value n d v y := by
  induction d with
  | zero => exact h
  | succ d ih => exact add_le_add (mul_le_mul_right (ih (fun i => p i.succ)) _) (p 0)

theorem omega_left (n : ℕ) : ω * A n = A n := by
  have f := slim_fixed n
  have c := isPrincipal_add_omega0_opow (A n)
  rw [f] at c
  have e := c.add_eq_right (R5ZFan.fixed_gt f)
  calc
    _ = ω ^ (1:O) * ω ^ A n := by rw [opow_one,f]
    _ = A n := by rw [←opow_add,e,f]

theorem stamped (h : u < span n (d+1) b) (i : ℕ) : ω * u + (i : O) < span n (d+1) b := by
  rw [span_succ] at h ⊢
  have g := (Ordinal.mod_lt u (pos n).ne')
  have m := omega_small (slim_fixed n)
  have k : ω * (u % A n) + (i : O) < A n :=
    add_small (slim_fixed _) (mul_small (slim_fixed _) m g) ((natCast_lt_omega0 _).trans m)
  calc
    _ = A n * (u / A n) + (ω * (u % A n) + (i : O)) := by
      rw [←add_assoc]
      conv => lhs;arg 1;arg 2;rw [←Ordinal.div_add_mod u (A n)]
      rw [mul_add,←mul_assoc,omega_left]
    _ < A n * (u / A n) + A n := add_lt_add_right k _
    _ ≤ _ := by
      rw [←Ordinal.mul_succ]
      exact mul_le_mul_right
        (Order.succ_le_of_lt ((Ordinal.lt_mul_iff_div_lt (pos n).ne').mp h)) _

theorem stamped_any (e : ω ^ b = b) (h : u < span n d b) (i : ℕ) : ω * u + (i : O) < span n d b := by
  cases d with
  | zero => exact add_small e (mul_small e (omega_small e) h) ((natCast_lt_omega0 _).trans (omega_small e))
  | succ _ => exact stamped h i
end
end R5ZSelfWide
