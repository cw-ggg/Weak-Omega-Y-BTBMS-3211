import R5ZCheckMatrix

/-!
`bands.cpp` 的插值系数。`q` 是目标次数加一，`m` 是取样上限。
证明相邻系数的精确乘除式以及一、三、六阶插值逐项等于原递推。
-/
set_option maxHeartbeats 2000000
namespace R5ZCheck.Interpolation
open R5ZCheck.Matrix

def weight (q m i : ℕ) := q.choose i * (q-i-1).choose (m-i)

theorem first (q m : ℕ) : weight q m 0 = (q-1).choose m := by simp [weight]

theorem init_step (q i : ℕ) (h : i+1 < q) :
    (q-1).choose i * (q-(i+1)) / (i+1) = (q-1).choose (i+1) := by
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [Nat.choose_succ_right_eq,show q-(i+1) = q-1-i by omega]

theorem adjacent (q m i : ℕ) (h : m < q) (u : i < m) :
    weight q m i * (q-i) * (m-i) / ((i+1)*(q-i-1)) = weight q m (i+1) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (by omega))
  have a := Nat.choose_succ_right_eq q i
  have b := Nat.add_one_mul_choose_eq (q-i-2) (m-i-1)
  rw [show q-i-2+1 = q-i-1 by omega,show m-i-1+1 = m-i by omega] at b
  unfold weight
  rw [show q-(i+1)-1 = q-i-2 by omega,show m-(i+1) = m-i-1 by omega]
  grind only

theorem diag (q m : ℕ) : weight q m m = q.choose m := by simp [weight]

theorem update (q m i : ℕ) (h : m < q) (u : i ≤ m) :
    weight q (m+1) i + weight q m i = q.choose (m+1) * (m+1).choose i := by
  unfold weight
  rw [Nat.choose_mul (by omega : i ≤ m+1),← Nat.mul_add,
    show m+1-i = m-i+1 by omega]
  have k := Nat.choose_succ_succ' (q-i-1) (m-i)
  rw [show q-i-1+1 = q-i by omega] at k
  rw [k,Nat.add_comm]

/-- 积分权的符号为 `(-1)^(m-i)`。递推相抵，得到牛顿形式。 -/
theorem signed (q m i : ℕ) (h : m < q) (u : i ≤ m) :
    (weight q (m+1) i : ℤ) = (q.choose (m+1) : ℤ) * ((m+1).choose i : ℤ) - weight q m i := by
  rw [← Int.natCast_mul,← update _ _ _ h u,Int.natCast_add];omega

def closed (q : ℕ) : Lower :=
  let a := q + 2*q.choose 2 + q.choose 3
  ⟨q, a, q+q.choose 2,
    q+6*q.choose 2+16*q.choose 3+22*q.choose 4+15*q.choose 5+4*q.choose 6,
    q+5*q.choose 2+11*q.choose 3+11*q.choose 4+4*q.choose 5, a⟩

theorem closed_eq (q : ℕ) : steps q = closed q := by
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => rfl
    | succ q =>
      change mat (q+1) = closed (q+1+1)
      rw [Matrix.closed]
      simp only [explicit,sec,Matrix.diag,bottom,middle,Drops.coeff,closed]
      congr 1 <;> simp only [Nat.choose_succ_succ',
        Nat.choose_zero_right,Nat.choose_one_right,Nat.reduceAdd] <;> omega

/-- 只差原程序的循环写法。依次施加带符号的样本权。 -/
def blend₁ (q : ℕ) (f : Lower → ℕ) : ℤ :=
  (weight q 1 1 : ℤ)*f (steps 1) - (weight q 1 0 : ℤ)*f (steps 0)

def blend₃ (q : ℕ) (f : Lower → ℕ) : ℤ :=
  (weight q 3 3 : ℤ)*f (steps 3) - (weight q 3 2 : ℤ)*f (steps 2) +
  (weight q 3 1 : ℤ)*f (steps 1) - (weight q 3 0 : ℤ)*f (steps 0)

def blend₆ (q : ℕ) (f : Lower → ℕ) : ℤ :=
  (weight q 6 6 : ℤ)*f (steps 6) - (weight q 6 5 : ℤ)*f (steps 5) +
  (weight q 6 4 : ℤ)*f (steps 4) - (weight q 6 3 : ℤ)*f (steps 3) +
  (weight q 6 2 : ℤ)*f (steps 2) - (weight q 6 1 : ℤ)*f (steps 1) +
  (weight q 6 0 : ℤ)*f (steps 0)

theorem one (q : ℕ) (h : 1 < q) : blend₁ q Lower.x = (steps q).x ∧
    blend₁ q (fun _ => 1) = 1 := by
  have a := update q 0 0 (by omega) (by omega)
  rw [diag,Nat.choose_zero_right,Nat.choose_zero_right,Nat.choose_one_right] at a
  simp only [Nat.reduceAdd] at a
  rw [closed_eq]
  change (weight q 1 1 : ℤ)*1 - (weight q 1 0 : ℤ)*0 = q ∧
    (weight q 1 1 : ℤ)*1 - (weight q 1 0 : ℤ)*1 = 1
  rw [diag,Nat.choose_one_right]; omega
-- TABLES

theorem three (q : ℕ) (h : 3 < q) :
    blend₃ q Lower.x = (steps q).x ∧
    blend₃ q Lower.a = (steps q).a ∧
    blend₃ q Lower.b = (steps q).b ∧
    blend₃ q (fun _ => 1) = 1 := by
  have d0 : weight q 0 0 = 1 := by simp [diag]
  have d1 : weight q 1 1 = q := by simp [diag]
  have u10 : weight q 1 0 + weight q 0 0 = q * 1 :=
    by have a := update q 0 0 (by omega) (by decide)
       rw [show Nat.choose (0+1) 0 = 1 by decide,Nat.choose_one_right] at a
       exact a
  have d2 : weight q 2 2 = q.choose 2 := by simp [diag]
  have u20 : weight q 2 0 + weight q 1 0 = q.choose 2 * 1 :=
    by have a := update q 1 0 (by omega) (by decide)
       rw [show Nat.choose (1+1) 0 = 1 by decide] at a
       exact a
  have u21 : weight q 2 1 + weight q 1 1 = q.choose 2 * 2 :=
    by have a := update q 1 1 (by omega) (by decide)
       rw [show Nat.choose (1+1) 1 = 2 by decide] at a
       exact a
  have d3 : weight q 3 3 = q.choose 3 := by simp [diag]
  have u30 : weight q 3 0 + weight q 2 0 = q.choose 3 * 1 :=
    by have a := update q 2 0 (by omega) (by decide)
       rw [show Nat.choose (2+1) 0 = 1 by decide] at a
       exact a
  have u31 : weight q 3 1 + weight q 2 1 = q.choose 3 * 3 :=
    by have a := update q 2 1 (by omega) (by decide)
       rw [show Nat.choose (2+1) 1 = 3 by decide] at a
       exact a
  have u32 : weight q 3 2 + weight q 2 2 = q.choose 3 * 3 :=
    by have a := update q 2 2 (by omega) (by decide)
       rw [show Nat.choose (2+1) 2 = 3 by decide] at a
       exact a
  rw [closed_eq q]
  refine ⟨?_,?_,?_,?_⟩
  · change (weight q 3 3 : ℤ)*3 - (weight q 3 2 : ℤ)*2 + (weight q 3 1 : ℤ)*1 - (weight q 3 0 : ℤ)*0 = (closed q).x
    simp only [closed]
    omega
  · change (weight q 3 3 : ℤ)*10 - (weight q 3 2 : ℤ)*4 + (weight q 3 1 : ℤ)*1 - (weight q 3 0 : ℤ)*0 = (closed q).a
    simp only [closed]
    omega
  · change (weight q 3 3 : ℤ)*6 - (weight q 3 2 : ℤ)*3 + (weight q 3 1 : ℤ)*1 - (weight q 3 0 : ℤ)*0 = (closed q).b
    simp only [closed]
    omega
  · change (weight q 3 3 : ℤ)*1 - (weight q 3 2 : ℤ)*1 + (weight q 3 1 : ℤ)*1 - (weight q 3 0 : ℤ)*1 = 1
    omega

theorem six (q : ℕ) (h : 6 < q) :
    blend₆ q Lower.x = (steps q).x ∧
    blend₆ q Lower.a = (steps q).a ∧
    blend₆ q Lower.b = (steps q).b ∧
    blend₆ q Lower.c = (steps q).c ∧
    blend₆ q Lower.e = (steps q).e ∧
    blend₆ q Lower.f = (steps q).f ∧
    blend₆ q (fun _ => 1) = 1 := by
  have d0 : weight q 0 0 = 1 := by simp [diag]
  have d1 : weight q 1 1 = q := by simp [diag]
  have u10 : weight q 1 0 + weight q 0 0 = q * 1 :=
    by have a := update q 0 0 (by omega) (by decide)
       rw [show Nat.choose (0+1) 0 = 1 by decide,Nat.choose_one_right] at a
       exact a
  have d2 : weight q 2 2 = q.choose 2 := by simp [diag]
  have u20 : weight q 2 0 + weight q 1 0 = q.choose 2 * 1 :=
    by have a := update q 1 0 (by omega) (by decide)
       rw [show Nat.choose (1+1) 0 = 1 by decide] at a
       exact a
  have u21 : weight q 2 1 + weight q 1 1 = q.choose 2 * 2 :=
    by have a := update q 1 1 (by omega) (by decide)
       rw [show Nat.choose (1+1) 1 = 2 by decide] at a
       exact a
  have d3 : weight q 3 3 = q.choose 3 := by simp [diag]
  have u30 : weight q 3 0 + weight q 2 0 = q.choose 3 * 1 :=
    by have a := update q 2 0 (by omega) (by decide)
       rw [show Nat.choose (2+1) 0 = 1 by decide] at a
       exact a
  have u31 : weight q 3 1 + weight q 2 1 = q.choose 3 * 3 :=
    by have a := update q 2 1 (by omega) (by decide)
       rw [show Nat.choose (2+1) 1 = 3 by decide] at a
       exact a
  have u32 : weight q 3 2 + weight q 2 2 = q.choose 3 * 3 :=
    by have a := update q 2 2 (by omega) (by decide)
       rw [show Nat.choose (2+1) 2 = 3 by decide] at a
       exact a
  have d4 : weight q 4 4 = q.choose 4 := by simp [diag]
  have u40 : weight q 4 0 + weight q 3 0 = q.choose 4 * 1 :=
    by have a := update q 3 0 (by omega) (by decide)
       rw [show Nat.choose (3+1) 0 = 1 by decide] at a
       exact a
  have u41 : weight q 4 1 + weight q 3 1 = q.choose 4 * 4 :=
    by have a := update q 3 1 (by omega) (by decide)
       rw [show Nat.choose (3+1) 1 = 4 by decide] at a
       exact a
  have u42 : weight q 4 2 + weight q 3 2 = q.choose 4 * 6 :=
    by have a := update q 3 2 (by omega) (by decide)
       rw [show Nat.choose (3+1) 2 = 6 by decide] at a
       exact a
  have u43 : weight q 4 3 + weight q 3 3 = q.choose 4 * 4 :=
    by have a := update q 3 3 (by omega) (by decide)
       rw [show Nat.choose (3+1) 3 = 4 by decide] at a
       exact a
  have d5 : weight q 5 5 = q.choose 5 := by simp [diag]
  have u50 : weight q 5 0 + weight q 4 0 = q.choose 5 * 1 :=
    by have a := update q 4 0 (by omega) (by decide)
       rw [show Nat.choose (4+1) 0 = 1 by decide] at a
       exact a
  have u51 : weight q 5 1 + weight q 4 1 = q.choose 5 * 5 :=
    by have a := update q 4 1 (by omega) (by decide)
       rw [show Nat.choose (4+1) 1 = 5 by decide] at a
       exact a
  have u52 : weight q 5 2 + weight q 4 2 = q.choose 5 * 10 :=
    by have a := update q 4 2 (by omega) (by decide)
       rw [show Nat.choose (4+1) 2 = 10 by decide] at a
       exact a
  have u53 : weight q 5 3 + weight q 4 3 = q.choose 5 * 10 :=
    by have a := update q 4 3 (by omega) (by decide)
       rw [show Nat.choose (4+1) 3 = 10 by decide] at a
       exact a
  have u54 : weight q 5 4 + weight q 4 4 = q.choose 5 * 5 :=
    by have a := update q 4 4 (by omega) (by decide)
       rw [show Nat.choose (4+1) 4 = 5 by decide] at a
       exact a
  have d6 : weight q 6 6 = q.choose 6 := by simp [diag]
  have u60 : weight q 6 0 + weight q 5 0 = q.choose 6 * 1 :=
    by have a := update q 5 0 (by omega) (by decide)
       rw [show Nat.choose (5+1) 0 = 1 by decide] at a
       exact a
  have u61 : weight q 6 1 + weight q 5 1 = q.choose 6 * 6 :=
    by have a := update q 5 1 (by omega) (by decide)
       rw [show Nat.choose (5+1) 1 = 6 by decide] at a
       exact a
  have u62 : weight q 6 2 + weight q 5 2 = q.choose 6 * 15 :=
    by have a := update q 5 2 (by omega) (by decide)
       rw [show Nat.choose (5+1) 2 = 15 by decide] at a
       exact a
  have u63 : weight q 6 3 + weight q 5 3 = q.choose 6 * 20 :=
    by have a := update q 5 3 (by omega) (by decide)
       rw [show Nat.choose (5+1) 3 = 20 by decide] at a
       exact a
  have u64 : weight q 6 4 + weight q 5 4 = q.choose 6 * 15 :=
    by have a := update q 5 4 (by omega) (by decide)
       rw [show Nat.choose (5+1) 4 = 15 by decide] at a
       exact a
  have u65 : weight q 6 5 + weight q 5 5 = q.choose 6 * 6 :=
    by have a := update q 5 5 (by omega) (by decide)
       rw [show Nat.choose (5+1) 5 = 6 by decide] at a
       exact a
  rw [closed_eq q]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (weight q 6 6 : ℤ)*6 - (weight q 6 5 : ℤ)*5 + (weight q 6 4 : ℤ)*4 - (weight q 6 3 : ℤ)*3 + (weight q 6 2 : ℤ)*2 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).x
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*56 - (weight q 6 5 : ℤ)*35 + (weight q 6 4 : ℤ)*20 - (weight q 6 3 : ℤ)*10 + (weight q 6 2 : ℤ)*4 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).a
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*21 - (weight q 6 5 : ℤ)*15 + (weight q 6 4 : ℤ)*10 - (weight q 6 3 : ℤ)*6 + (weight q 6 2 : ℤ)*3 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).b
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*840 - (weight q 6 5 : ℤ)*350 + (weight q 6 4 : ℤ)*126 - (weight q 6 3 : ℤ)*37 + (weight q 6 2 : ℤ)*8 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).c
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*490 - (weight q 6 5 : ℤ)*224 + (weight q 6 4 : ℤ)*89 - (weight q 6 3 : ℤ)*29 + (weight q 6 2 : ℤ)*7 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).e
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*56 - (weight q 6 5 : ℤ)*35 + (weight q 6 4 : ℤ)*20 - (weight q 6 3 : ℤ)*10 + (weight q 6 2 : ℤ)*4 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*0 = (closed q).f
    simp only [closed]
    omega
  · change (weight q 6 6 : ℤ)*1 - (weight q 6 5 : ℤ)*1 + (weight q 6 4 : ℤ)*1 - (weight q 6 3 : ℤ)*1 + (weight q 6 2 : ℤ)*1 - (weight q 6 1 : ℤ)*1 + (weight q 6 0 : ℤ)*1 = 1
    omega

/-- `weights` 在一、三、六阶的分界与各实际分量。 -/
def small (q : ℕ) (f : Lower → ℕ) : ℤ :=
  if q ≤ 1 then f (steps q) else blend₁ q f

def medium (q : ℕ) (f : Lower → ℕ) : ℤ :=
  if q ≤ 3 then f (steps q) else blend₃ q f

def large (q : ℕ) (f : Lower → ℕ) : ℤ :=
  if q ≤ 6 then f (steps q) else blend₆ q f

theorem exact_weights (q : ℕ) :
    (small q Lower.x = (steps q).x ∧ small q (fun _ => 1) = 1) ∧
    (medium q Lower.x = (steps q).x ∧ medium q Lower.a = (steps q).a ∧
      medium q Lower.b = (steps q).b ∧ medium q (fun _ => 1) = 1) ∧
    (large q Lower.x = (steps q).x ∧ large q Lower.a = (steps q).a ∧
      large q Lower.b = (steps q).b ∧ large q Lower.c = (steps q).c ∧
      large q Lower.e = (steps q).e ∧ large q Lower.f = (steps q).f ∧
      large q (fun _ => 1) = 1) := by
  refine ⟨?_,?_,?_⟩
  · unfold small
    split
    · simp
    · exact one q (by omega)
  · unfold medium
    split
    · simp
    · exact three q (by omega)
  · unfold large
    split
    · simp
    · exact six q (by omega)

end R5ZCheck.Interpolation
