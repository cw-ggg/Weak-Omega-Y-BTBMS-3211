import R5ZFeeOuterHat
/-! §11.2. 帽的末位修正与两种可见末标。普通片的 ε 末叶另行解释。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y
variable {c : State} {v : Word}

def tau := walk true (fun c x => delta c x == 2) (fun _ r => r)

@[simp] theorem tau_one {x : ℕ} : tau c [x] = (delta c x == 2) := rfl
@[simp] theorem tau_cons {x y : ℕ} : tau c (x::y::v) = tau (advance c x) (y::v) := rfl

/-- 末修正真正发生，恰好对应可见差三。 -/
theorem hat_mark (c : State) (v : Word) :
    (hat c v = v ↔ star c v = false) ∧ (hat c v < v ↔ star c v = true) := by
  induction v generalizing c with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil =>
      by_cases e : delta c x = 3
      · have l : 0 < x := by unfold delta at e;split at e <;> omega
        simp [e,List.cons_lt_cons_iff,show x-1 < x by omega,show x-1 ≠ x by omega]
      simp [e]
    | cons y t =>
      rw [hat_cons,star_cons]
      simpa using ih (advance c x)

/-- 对非空高首段，末降后可见差二来自旧有差二或新降的差三。 -/
theorem tau_hat (l : v ≠ []) : tau c (hat c v) = (tau c v || star c v) := by
  induction v generalizing c with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil =>
      by_cases e : delta c x = 3
      · simp [e,(lower_three e).2]
      simp [e]
    | cons y t =>
      rw [hat_cons,tau_cons,star_cons]
      have ne : hat (advance c x) (y::t) ≠ [] := by cases t <;> simp
      have k := ih (c:=advance c x) (by simp)
      obtain ⟨z,w,b⟩ := List.exists_cons_of_ne_nil ne
      rw [b,tau_cons,← b,k]

end R5Z.Outer.Y
