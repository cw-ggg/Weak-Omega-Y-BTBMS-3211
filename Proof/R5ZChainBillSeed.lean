import R5ZChainBillNormal

/-! 第七列窗口在第五列坐标中是精确的幂子列，零支位于 ω²。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {T V : Table} {α : Ordinal.{0}}

theorem chart_seven (h : Window 0 T) : Chart T ∧ Arm T 5 := by
  obtain ⟨i,p⟩ := h
  refine ⟨⟨i,weaken p (by decide)⟩,?_⟩
  have z := arm_start i
  generalize Blocks.B 0 (i+1) = V at p z
  induction p with
  | refl => exact z
  | tail _ e ih => exact ih (z.inner e)

theorem seven (h : Window 0 T) : wt 5 T = ω^(1+wt 7 T) ∧ convert (ω^(1+wt 7 T)) = wt 4 T := by
  obtain ⟨u,b⟩ := chart_seven h
  have s : wt 5 T = ω^(1+wt 7 T) := by
    rw [b.formula,wt_empty (by rw [take_n];omega : (T.take 5).n ≤ 5),zero_add]
  exact ⟨s,by rw [← s,u.value]⟩

theorem seed : convert (ω*ω) = rho (row 0 0) ∧ ω*ω < rho (left 0) := by
  have h : Window 0 (Blocks.B 0 0) := ⟨0,branch_path 0 (by decide)⟩
  have k : wt 7 (Blocks.B 0 0) = 1 := by
    rw [original,blocked Zero.root.1 Zero.root.2 (by decide) le_rfl,
      wt_empty (by rw [take_n];omega : ((board (R5ZChain.branch 0 0)).take 7).n ≤ 7),Order.succ_eq_add_one,zero_add]
  obtain ⟨m,y⟩ := seven h
  rw [k,opow_add,opow_one] at m y
  exact ⟨y.trans (Segment.cut 0 0).2.1,m.symm.trans_lt (chart_seven h).1.below.2⟩

theorem next (i : ℕ) : convert (rho (row 0 i)) = rho (row 0 (i+1)) := by
  have g : Chart (Blocks.B 0 (i+1)) := ⟨_,.refl⟩
  rw [← lower_exact i,g.value,(Segment.cut 0 _).2.1]

theorem start_value : convert 0 = 1 := by
  have k : Chart ((Blocks.B 0 1).take 5) := ⟨0,R5ZChainContinue.truncate le_rfl (by rw [Blocks.shape];omega)⟩
  have w : ((Blocks.B 0 1).take 5).n = 5 := by rw [take_n,Blocks.shape];decide
  have v := k.value
  rw [wt_empty w.le,wt_blank w le_rfl,wt_empty (by rw [take_n];omega : (((Blocks.B 0 1).take 5).take 4).n ≤ 4),
    Order.succ_eq_add_one,zero_add] at v
  · exact v
  intro g i l m;exact l.not_gt (Table.lt m)

theorem launch : ω ≤ convert 1 ∧ ω*ω ≤ convert ω := by
  have v : ω < rho (left 0) := lt_of_le_of_lt (by
    nth_rw 1 [← mul_one ω];exact (isNormal_mul_right omega0_pos).monotone one_lt_omega0.le) seed.2
  have z (n : ℕ) : ω*n ≤ convert n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← Order.succ_eq_add_one]
      exact (add_le_add_left ih _).trans (jump (isSuccLimit_omega0.succ_lt (natCast_lt_omega0 _)|>.trans v))
  refine ⟨by simpa using z 1,?_⟩
  conv => lhs;rhs;rw [← Ordinal.iSup_natCast]
  rw [(isNormal_mul_right omega0_pos).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (z n).trans (strict (natCast_lt_omega0 _)).le
end R5ZChainBill
