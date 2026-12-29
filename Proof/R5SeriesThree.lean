import R5SeriesRise

/-! 普通下标 1 的逆像。弱侧末位减至 3，再独立复制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics OmegaY.Expansion
open OmegaY.PTO (rho b child)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K m n : ℕ}

def stem (K m : ℕ) := [K+3,2,K+5] ++ List.replicate m 4

theorem val_four (K m : ℕ) : (wrow K m).val.val = (1::stem K m) ++ [4] := by
  rw [wrow_val,stem]
  change [1,K+3,2,K+5] ++ (4 :: List.replicate m 4) =
    ([1,K+3,2,K+5] ++ List.replicate m 4) ++ [4]
  rw [List.append_assoc,← List.replicate_succ',List.replicate_succ]

theorem down_path (K m : ℕ) : ∃ s : Expr, Path (wrow K m).val s ∧ s.val = (1::stem K m) ++ [3] :=
  R5PointWeak.decrease (val_four K m) (by decide) (by decide)

def three (K m : ℕ) : GeneratedExpr :=
  ⟨(down_path K m).choose,by
    obtain ⟨j,p⟩ := (wrow K m).property
    exact ⟨j,p.trans (down_path K m).choose_spec.1⟩⟩

theorem val_three (K m : ℕ) : (three K m).val.val = (1::stem K m) ++ [3] :=
  (down_path K m).choose_spec.2

theorem three_eq (K m : ℕ) : board (three K m) = (rep_peak K m).down := by
  have y := lower_code (s:=(wrow K m).val) (t:=(three K m).val)
    (val_four _ _) (by decide) (val_three _ _)
  rw [show (1::stem K m).length = 4+m by simp [stem];omega] at y
  obtain ⟨g,i,p,v⟩ := y
  obtain ⟨rfl,rfl⟩ := p.unique (rep_peak K m)
  exact v.symm

theorem three_size (K m : ℕ) : (board (three K m)).n = 4+m+1 := by rw [three_eq];rfl

theorem three_peak (K m : ℕ) : (board (three K m)).Peak (4+m) G 2 := by
  rw [three_eq]
  refine ⟨(rep_down _ _ le_rfl).mpr ⟨rfl,rfl⟩,?_⟩
  intro g i y
  rcases lt_or_ge i 2 with v|v
  · exact ⟨(wrow_cross K m v (by omega) (((rep_peak K m).left_iff v).mp y)).1.le,fun _ => v.le⟩
  have s := (rep_down K m v).mp y
  exact ⟨s.1.le,fun _ => s.2.le⟩

theorem three_attach (K m : ℕ) : Attached (board (three K m)) 0 2 := by
  rw [three_eq]
  intro g i j l b r u
  rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|t
  · rw [(rep_peak K m).left_iff b]
    rw [wrow_attach K m l b (by decide : 2 ≤ 2) (by rw [row_size];omega)]
  rw [(rep_peak K m).down_same t]
  exact wrow_attach _ _ l b r (by rw [row_size];omega)

theorem three_prev (K m : ℕ) : (board (three K m)).take (4+m) = prev K m := by
  rw [three_eq,prev]
  exact (rep_peak K m).down_same.cuts (by rw [Peak.down_n];omega) (by rw [row_size]; omega)

theorem three_start (K m : ℕ) : (board (three K m)).take 2 = base (K+1) := by
  rw [← take_take _ (show 2 ≤ 4+m by omega),three_prev,prev,take_take _ (by omega),wrow2]

theorem three_low (K m : ℕ) : Cross (board (three K m)) 2 1 := by
  rw [three_eq];exact (wrow_cross K m).down (rep_peak _ _) le_rfl

theorem three_steps (K m n : ℕ) : rho (child (three K m) n) =
    b (K+1) * ω ^ (level K m * (↑n+1)) := by
  rw [← core,native _ (three_size K m) (three_peak K m),wt_power (cross_zero _ _)
    (by decide : 0 < 2) ((three_attach K m).next _ le_rfl _),term_cut _ _ (by omega),three_start,
    wt_repeat _ (three_low K m),three_prev,prev_level]
  exact congrArg (fun x => x * ω ^ (level K m * (↑n+1))) (core _)

theorem three_rank (K m : ℕ) : rho (three K m) = b (K+1) * ω ^ (level K m * ω) := by
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) (three_attach K m),three_start,
    wt_single (three_peak _ _) (three_size K m) (three_low K m),three_prev,prev_level]
  exact congrArg (fun x => x * ω ^ (level K m * ω)) (core _)

theorem bridge (K m : ℕ) : rho (child (three (K+1) (m+1)) 1) =
    R5TriProbe.R (R5PointAnchor.child (orow (K+1) (m+1)) 1) := by
  have k : b (K+2) < level (K+1) (m+1) := level_strict _ (Nat.succ_pos m)
  have p : IsPrincipal (· + ·) (level (K+1) (m+1)) := by
    rw [← level_fixed (K+1) (m+1)];exact isPrincipal_add_omega0_opow _
  rw [three_steps,orow_step,orow_base,Nat.cast_one,mul_add,mul_one,opow_add,← mul_assoc]
  have e : b (K+2)*ω ^ level (K+1) (m+1) = level (K+1) (m+1) := by
    rw [← fixed (by omega : 1 ≤ K+2),← opow_add,p.add_eq_right k,level_fixed]
  rw [e]

end
end R5Series
