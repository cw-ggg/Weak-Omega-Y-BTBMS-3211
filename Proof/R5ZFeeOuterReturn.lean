import R5ZFeeOuterRecord
/-! §11.3. 只从实表截取两份严格记录字，比较有序表的任意一次外根返回。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr Generated)
open OneY.Normalization (push)
variable {A : Table} {x p d j : ℕ}

/-- 该根以后直到原表末尾的完整记录字。 -/
noncomputable def after (A : Table) (p : ℕ) : List (List Item) :=
  (List.range' (p+1) (A.n-(p+1))).map (records A)

noncomputable def forecast (A : Table) (p d : ℕ) :=
  (after A p).map (List.map (moved p d))

@[simp] theorem after_len : (after A p).length = A.n-(p+1) := by simp [after]
@[simp] theorem forecast_len : (forecast A p d).length = A.n-(p+1) := by simp [forecast]

theorem actual {i : ℕ} (h : i < (after A (p+d)).length) :
    (after A (p+d))[i] = records A (p+1+i+d) := by
  simp [after,show p+d+1+i = p+1+i+d by omega]

theorem expected {i : ℕ} (h : i < (forecast A p d).length) :
    (forecast A p d)[i] = (records A (p+1+i)).map (moved p d) := by simp [forecast,after]

/-- 不要求事先知道任何复制列存在，只用实表上的严格记录相等。 -/
theorem extend (o : A.Ordered) (r : A.Return p (p+d)) (l : p < j)
    (e : ∀ x, p < x → x < j → records A (x+d) = (records A x).map (moved p d)) :
    A.Slide A p d j := by
  induction j,l using Nat.le_induction with
  | base => exact Failure.start o r
  | succ x l ih =>
    obtain ⟨B,m⟩ := move_last (ih (fun y t a => e y t (by omega))) l
    have w := (record_slide m.slide l (Nat.lt_succ_self x)).trans (e x l (by omega)).symm
    have a : Agree (col B (x+d)) (col A (x+d)) (x+d) := by
      rcases m.pre.tri with b|b|b
      · exact ((record_lt m.pre b).ne w).elim
      · exact b
      exact ((record_lt m.pre.symm b).ne w.symm).elim
    exact m.slide.target (m.pre.column a) (fun i y => by unfold push;split <;> omega)

/-- 首次越界当且仅当原表两份字在相应列以前相等，移号一方在该列较小。 -/
theorem over_iff (o : A.Ordered) (r : A.Return p (p+d)) (u : 0 < d) :
    A.Over p d j ↔ p < j ∧ j+d < A.n ∧
    (∀ x, p < x → x < j → records A (x+d) = (records A x).map (moved p d)) ∧
    (records A j).map (moved p d) < records A (j+d) := by
  constructor
  · intro w
    obtain ⟨B,s,e,b⟩ := w.failed
    exact ⟨w.start,w.bound_end,fun _ l t => record_slide w.prior l t,
      (record_slide s w.start (Nat.lt_succ_self _)).symm.trans_lt (record_lt e b)⟩
  rintro ⟨l,_,y,t⟩
  obtain ⟨B,m⟩ := move_last (extend o r l y) l
  rw [← record_slide m.slide l (Nat.lt_succ_self _)] at t
  refine ⟨u,l,B,m.slide,m.pre,?_⟩
  rcases m.pre.tri with b|b|b
  · exact b
  · exact (t.ne (record_eq b)).elim
  exact (t.not_gt (record_lt m.pre.symm b)).elim

theorem failed_iff (o : A.Ordered) (r : A.Return p (p+d)) (u : 0 < d) :
    (∃ j, A.Over p d j) ↔ forecast A p d < after A (p+d) := by
  have a := after_len (A:=A) (p:=p+d)
  have f := forecast_len (A:=A) (p:=p) (d:=d)
  rw [List.lt_iff_exists]
  constructor
  · rintro ⟨j,w⟩
    obtain ⟨l,t,e,b⟩ := (over_iff o r u).mp w
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    refine .inr ⟨i,by omega,by omega,?_,?_⟩
    · intro k hk
      rw [actual,expected];exact (e _ (by omega) (by omega)).symm
    rw [actual,expected];exact b
  rintro (⟨_,t⟩|⟨i,h,k,e,b⟩)
  · omega
  rw [actual,expected] at b
  refine ⟨p+1+i,(over_iff o r u).mpr ⟨by omega,by omega,?_,b⟩⟩
  intro x l t
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have y := e m (by omega)
  rw [actual,expected] at y
  exact y.symm

/-- (11.5) 在真实严格记录字上的版本。严格性来自源中多出的 d 列。 -/
theorem anchor (o : A.Ordered) (r : A.Return p (p+d)) (u : 0 < d) (t : p+d < A.n) :
    (∀ j, ¬ A.Over p d j) ↔ after A (p+d) < forecast A p d := by
  have ne : after A (p+d) ≠ forecast A p d := by
    intro e
    have h := congrArg List.length e
    rw [after_len,forecast_len] at h; omega
  rw [← not_exists,failed_iff o r u,not_lt]
  exact ⟨fun e => e.lt_of_ne ne,le_of_lt⟩

theorem over_root (w : A.Over p d j) : A.Return p (p+d) ∧ p+d < A.n :=
  ⟨fun ⦃_ _⦄ l => (w.prior.late w.start le_rfl l).symm,
    (Nat.add_lt_add_right w.start d).trans w.bound_end⟩

theorem generated_iff (s : Expr) :
    Generated s ↔ ∀ p d, 0 < d → p+d < len s → (code s).Return p (p+d) →
      after (code s) (p+d) < forecast (code s) p d := by
  rw [← return_iff,← code_n]
  constructor
  · exact fun g p d u t r => (anchor (code_order _) r u t).mp (fun _ w => g w)
  intro h p d j w
  obtain ⟨r,t⟩ := over_root w
  exact (anchor (code_order _) r w.width t).mpr (h _ _ w.width t r) j w

end R5Z.Outer
