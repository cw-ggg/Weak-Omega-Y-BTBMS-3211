import R5SeriesMatch
import R5SeriesIterate

/-! 同一高位区间内任意有限次的下一 ε 数及其全部弱侧孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.PTO (b rho)
open R5PointAnchor (child code)
open R5TriProbe (R node)
open R5Series.Ord (Jk Mk)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section

abbrev orow (k m : ℕ) := child (Mk k) m

theorem orow_rank (K m : ℕ) : R (orow (K+1) m) = level (K+1) (m+1) := by
  induction m with
  | zero => rw [orow,Ord.M_zero,jump_value,level_succ,level_zero]
  | succ m ih =>
    have g : ω ^ R (orow (K+1) m) = R (orow (K+1) m) := by rw [ih];exact level_fixed _ _
    rw [orow,R5PointAnchor.double_rank (Ord.M_succ (K+1) m) (Ord.M_ready _ _) g,← orow,ih,level_succ (K+1) (m+1)]

theorem m_row (K m : ℕ) : rho (wrow (K+1) m) = R (orow (K+1) m) := by
  rw [orow_rank,wrow_rank]

theorem m_value (K : ℕ) : rho (five (K+1)) = R (Mk (K+1)) := by
  have l : R5PointAnchor.Live (code (Mk (K+1))) := ⟨_,_,_,_,Ord.codeM _⟩
  have t : (⨆ n, rho (wrow (K+1) n)) = rho (five (K+1)) :=
    R5PointWeak.Seam.ext_lub _ _ (by decide : 1 < 5)
  rw [← t,R5PointAnchor.rank_limit l]
  exact congrArg iSup (funext (m_row K))

theorem m_fixed (K : ℕ) : ω ^ R (Mk (K+1)) = R (Mk (K+1)) := by
  have l : R5PointAnchor.Live (code (Mk (K+1))) := ⟨_,_,_,_,Ord.codeM _⟩
  rw [R5PointAnchor.rank_limit l,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply congrArg iSup;funext n
  change ω ^ R (orow _ n) = R (orow _ n)
  rw [orow_rank]; exact level_fixed _ _

theorem orow_step (K m n : ℕ) : R (child (orow (K+1) m) (n+1)) =
    level (K+1) m * ω ^ R (child (orow (K+1) m) n) := by
  cases m with
  | zero =>
    rw [orow,Ord.M_zero,R5PointAnchor.double_step (Ord.codeJ _) (Ord.node_ready _) n,base_eq]
    rfl
  | succ m =>
    rw [orow,R5PointAnchor.double_step (Ord.M_succ (K+1) m) (Ord.M_ready _ _) n]
    exact congrArg (fun x => x * ω ^ R (child (orow (K+1) (m+1)) n)) (orow_rank K m)

theorem orow_base (K m : ℕ) : R (child (orow (K+1) m) 0) = level (K+1) m := by
  cases m with
  | zero => rw [orow,Ord.M_zero,J_zero,base_eq];rfl
  | succ m =>
    rw [orow,R5PointAnchor.double_zero (Ord.M_succ (K+1) m) (Ord.M_ready _ _)]
    exact orow_rank _ _

theorem next_local (K m n : ℕ) : wt 2 (term (rep_peak (K+1) m) n) =
    R (child (orow (K+1) m) n) := by
  induction n with
  | zero => rw [term_zero,orow_base]; exact prev_level _ _
  | succ n ih => rw [rep_step,prev_level,ih,orow_step]

theorem next_global (K m n : ℕ) : rho (OmegaY.PTO.child (wrow (K+1) m) n) =
    b (K+2) * ω ^ R (child (orow (K+1) m) n) := by
  rw [← core,native _ (row_size _ _) (rep_peak _ _),wt_power (cross_zero _ _)
    (by decide : 0 < 2) ((wrow_attach _ _).next (rep_peak _ _) le_rfl n),
    term_cut _ _ (by omega),wrow2,next_local]
  exact congrArg (fun x => x * ω ^ R (child (orow _ m) n)) (core _)

theorem interior (K m n : ℕ) : rho (OmegaY.PTO.child (wrow (K+1) m) (n+1)) =
    R (child (orow (K+1) m) (n+2)) := by
  let r := R (child (orow (K+1) m) (n+1))
  have below : level (K+1) m < r := by
    have z := strictMono_nat_of_lt_succ (fun i => term_inc (rep_peak (K+1) m) le_rfl i)
    have h := z (Nat.succ_pos n)
    dsimp at h
    rw [next_local,next_local,orow_base] at h
    exact h
  have t : b (K+2) ≤ level (K+1) m := (level_strict (K+1)).monotone (Nat.zero_le m)
  have add : IsPrincipal (· + ·) r := by
    unfold r
    rw [orow_step,← level_fixed (K+1) m,← opow_add]
    exact isPrincipal_add_omega0_opow _
  rw [next_global,orow_step K m (n+1)]
  change b (K+2) * ω ^ r = level (K+1) m * ω ^ r
  rw [← fixed (by omega : 1 ≤ K+2),← level_fixed (K+1) m,← opow_add,← opow_add,
    add.add_eq_right below,add.add_eq_right (t.trans_lt below)]

end
end R5Series
