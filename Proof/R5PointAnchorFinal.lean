import R5PointAnchorCut
/-! 普通侧的共尾性、各点严格关系及秩。 -/
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview TBMS.Native TBMSY.BTBMS.NER Ordinal
open R5TriProbe (R)
open scoped Ordinal

theorem increasing {x : Cut} (h : Live (code x)) : StrictMono (fun n => R (child x n)) := by
  obtain ⟨ne,live⟩ := live_std h
  exact fun i j l => (R5TriProbe.compare _ _).mpr (BTBMS.Closure.expand_strictMono
    (BTBMS.Closure.std_inL x.val.property) live ne l (expand x i) (expand x j))

theorem row_prev (k : ℕ) : child (row (k+2)) 1 = row (k+1) := by
  apply code_inj
  rw [row_succ,row_zero,row_code,← band_succ,seam,show 2-(k+2) = 0 by omega,
    List.replicate_zero,List.append_nil]
  rfl

theorem peak_steps (n : ℕ) :
    (code (child (row (n+2)) n)).columns = (code J).columns ++
      (List.range n).map (fun j => band (3+j) (n+2)) := by
  rw [row_cols]; congr 1
  apply List.map_congr_left
  intro j _
  rw [seam,show 2-(n+2) = 0 by omega,List.replicate_zero,List.append_nil]; rfl

theorem peak_bounds (n : ℕ) :
    R (row n) < R (child (row (n+3)) (n+1)) ∧ R (child (row (n+3)) (n+1)) < R (row (n+3)) := by
  refine ⟨?_,smaller (row_live _).ne _⟩
  have h := (increasing (row_live (n+3))).monotone (show 1 ≤ n+1 by omega)
  rw [row_prev (n+1)] at h
  exact (increasing T_live (show n < n+2 by omega)).trans_le h

theorem peak_cofinal : R T = ⨆ n, R (child (row (n+2)) n) := by
  apply le_antisymm
  · rw [T_rank]
    apply Ordinal.iSup_le
    intro n
    exact (peak_bounds n).1.le.trans (Ordinal.le_iSup _ (n+1))
  · exact Ordinal.iSup_le fun n => ((smaller (row_live _).ne n).trans (smaller T_live.ne _)).le

theorem D_steps (n : ℕ) : (code (child D n)).columns = (code J).columns ++
    (List.range n).map (fun j => (bare (3+j)).snoc (3+j) .nil) := by
  rw [row_cols]; rfl

theorem D_fixed : ω ^ R D = R D := row_fixed 2


theorem strict : R L < R J ∧ R J < R (row 0) ∧ R (row 0) < R mixed ∧
    R mixed < R (row 1) ∧ R (row 1) < R D ∧ R D < R T := by
  refine ⟨J_rank.symm ▸ OneY.PairPTO.epsilonAbove_lt _,?_,?_,smaller (row_live 1).ne 1,
    increasing T_live (by decide : 1 < 2),smaller T_live.ne _⟩
  · have h := smaller (row_live 0).ne 0; rw [row_zero] at h; exact h
  · have h := smaller (x := mixed) mixed_live.ne 1
    have z : R4Prefix.Path (code (row 0)) (code (child mixed 1)) := by
      apply R4Prefix.columns (gen _)
      rw [mixed_succ,mixed_zero,row_code,Expr.columns]
      exact ⟨(piece 0).tail,by rw [List.append_assoc]; rfl⟩
    obtain ⟨y,e,l⟩ := of_path z
    rw [code_inj e] at l
    exact l.trans_lt h

theorem ranks : R J = OneY.PairPTO.epsilonAbove (R L) ∧
    R (row 0) = ⨆ n : ℕ, (OneY.PairPTO.epsilonAbove^[n]) (R J) ∧
    R mixed = ⨆ n, R (child mixed n) ∧ R D = ⨆ n, R (child D n) ∧
    R T = ⨆ n, R (child (row (n+2)) n) :=
  ⟨J_rank,row0_rank,rank_limit mixed_live,row_rank 2,peak_cofinal⟩

theorem narrow : R5WEqualityWindow.termRank 0 < R L ∧
    R T < R5WEqualityWindow.termRank 1 ∧ R5WEqualityWindow.termRank 1 < R (R5TriProbe.node 2) := by
  refine ⟨(R5TriProbe.bounds (k := 1) (by decide)).1,?_,
    (R5TriProbe.bounds (k := 2) (by decide)).1⟩
  apply (R5TriProbe.compare T (R5WEqualityWindow.atTerm 1)).mpr
  exact (show R5TriAnchor.peak < R5TriProbe.A 2 1 by decide +kernel).trans_eq (R5TriProbe.at_zero 1)
end R5PointAnchor
