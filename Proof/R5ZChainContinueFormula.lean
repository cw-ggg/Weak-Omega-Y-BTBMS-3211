import R5ZChainContinueFive

/-! 从首根起的真实局部权。每个根和直接末端贡献 ω，非空串给出 1+α 次幂。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5ZChain (hi)
open Ordinal
open scoped Ordinal
variable {T V : Table} {a n p d x j r : ℕ}

theorem times_limit (b c : Ordinal.{0}) (h : 0 < c) :
    (⨆ n : ℕ, b + c*(↑n+1)) = b + c*ω := by
  have q : c*ω = ⨆ n : ℕ, c*(n : Ordinal) := by
    conv => lhs;rhs;rw [← Ordinal.iSup_natCast]
    exact (isNormal_mul_right h).map_iSup bddAbove_of_small
  apply le_antisymm
  · apply Ordinal.iSup_le;intro n
    rw [← Nat.cast_succ]
    exact (isNormal_add_right _).monotone ((isNormal_mul_right h).monotone (natCast_lt_omega0 _).le)
  rw [q,(isNormal_add_right _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le;intro n
  exact ((isNormal_add_right _).monotone ((isNormal_mul_right h).monotone
    (self_le_add_right _ _))).trans (Ordinal.le_iSup (fun n : ℕ => b+c*(↑n+1)) n)

theorem Arm.formula (o : Arm T p r) : wt (r+1) T = wt (r+1) (T.take p) + ω ^ (1+wt (p+2) T) := by
  induction T using Table.wellFounded.induction generalizing p with
  | h T ih =>
    rcases o.length.eq_or_lt with e|l
    · rw [o.empty e.symm,wt_empty e.ge,add_zero,opow_one]
    rcases o.split l with ⟨a,w,q,u,y⟩|⟨a,h,i,w,q,u⟩
    · have f (n : ℕ) : wt (r+1) (term q n) = wt (r+1) (T.take p) + ω ^ (1+wt (p+2) (T.take a)) * (↑n+1) := by
        induction n with
        | zero =>
          obtain ⟨b,g⟩ := o.copy w q u 0
          rw [ih _ (term_step q w o.begin 0).goes b,g,anchor,zero_mul,add_zero,
            term_cut _ _ q.left.le,Nat.cast_zero,zero_add,mul_one]
        | succ n r =>
          obtain ⟨b,g⟩ := o.copy w q u (n+1)
          rw [ih _ (term_step q w o.begin _).goes b,g,anchor,← border_succ q.left,term_head,r,
            Nat.cast_succ,add_assoc,mul_add _ ((n : Ordinal)+1) 1,mul_one]
      rw [y,Order.succ_eq_add_one,← add_assoc,opow_add,opow_one,wt_limit q w o.begin]
      simp_rw [f]
      exact times_limit _ _ (opow_pos _ omega0_pos)
    have e := o.begin
    have f (n : ℕ) : wt (r+1) (term q n) = wt (r+1) (T.take p) + ω ^ (1+wt (p+2) (term q n)) := by
      rw [ih _ (term_step q w u n).goes (o.inner (term_step q w u n)),term_cut _ _ (by have := q.left;omega : p ≤ a)]
    rw [wt_limit q w (by omega : r+1 ≤ i),wt_limit q w u,(isNormal_add_right _).map_iSup bddAbove_of_small,
      (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,(isNormal_add_right _).map_iSup bddAbove_of_small]
    simp_rw [f]

theorem lower_exact (i : ℕ) : wt 5 (Blocks.B 0 (i+1)) = OmegaY.PTO.rho (row 0 i) := by
  rw [(arm_start i).formula,wt_empty (by rw [take_n];omega : ((Blocks.B 0 (i+1)).take 5).n ≤ 5),zero_add,
    show 5+2 = 7+0*3 by decide,prior]
  have e := (Segment.cut 0 i).2.2.2.1
  rw [show 1 + OmegaY.PTO.rho (row 0 i) = OmegaY.PTO.rho (row 0 i) by
    apply Ordinal.one_add_of_omega0_le;rw [← e]
    exact (opow_one ω).symm.le.trans ((isNormal_opow one_lt_omega0).monotone (Segment.cut 0 i).2.2.1.le)]
  exact e
end R5ZChainContinue
