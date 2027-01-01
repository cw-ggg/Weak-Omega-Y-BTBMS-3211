import R5ZCantorLiftTowerChildren
/-! Each ordinary child strictly separates two consecutive translated values. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open R5TriProbe (L node child R compare increasing_A)
open R5Translator (EqualRank)
open R5ZYLiftPosition (b)
open OmegaY.PTO (rho)

theorem split (j : ℕ) : R (image (j+1)) < R (child 1 j) ∧ R (child 1 j) < R (image (j+2)) := by
  refine ⟨?_,(R5ZFullPairRank.ordered true j).1⟩
  cases j with
  | zero => rw [R5TriProbe.zero_rank 0]; exact R5TriProbe.upper_rank 0
  | succ k => exact (R5ZFullPairRank.ordered true k).2

theorem cuts (i j : ℕ) :
    (R (image i) < R (child 1 j) ↔ i ≤ j+1) ∧ (R (child 1 j) < R (image i) ↔ j+2 ≤ i) := by
  obtain ⟨u,v⟩ := split j
  by_cases h : i ≤ j+1
  · have p := (image_inc.monotone h).trans_lt u
    exact ⟨iff_of_true p h,iff_of_false p.not_gt (by omega)⟩
  have h' : j+2 ≤ i := by omega
  have p := v.trans_le (image_inc.monotone h')
  exact ⟨iff_of_false p.not_gt h,iff_of_true p h'⟩

theorem disjoint (i j : ℕ) : BTBMS.expand (L 1) j ≠ some (output i) := by
  rw [R5TriProbe.first,←image_word]
  intro e
  have eq : child 1 j = image i := Subtype.ext (Subtype.ext (Option.some.inj e))
  obtain ⟨p,q⟩ := cuts i j
  simp only [eq,lt_self_iff_false,false_iff] at p q
  omega

theorem lag (i : ℕ) : rho (R5ZYLiftPosition.weak i) < R (child 1 i) :=
  (floor i).trans_lt ((cuts i i).1.mpr (Nat.le_succ _))

theorem native_gap (i : ℕ) {t : BTBMS.Forest} (h : BTBMS.expand (L 1) i = some t) :
    ¬ EqualRank (b i) t := by
  rw [R5TriProbe.first] at h
  rw [R5ZFullPairRank.eq_iff (s:=R5ZYLiftPosition.weak i) (t:=child 1 i) rfl (Option.some.inj h)]
  exact (lag i).ne

theorem common_limit : (⨆ i, R (image i)) = R (node 1) ∧
    (⨆ i, rho (R5ZYLiftPosition.weak i)) = R (node 1) := by
  constructor
  · rw [←R5TriProbe.limit_A]
    exact le_antisymm (Ordinal.iSup_le fun i => ((cuts i i).1.mpr (Nat.le_succ _)).le.trans
      (Ordinal.le_iSup _ i)) (Ordinal.iSup_le fun j => (split j).2.le.trans (Ordinal.le_iSup _ (j+2)))
  rw [R5ZYLiftPosition.increasing.2.2.2]
  exact R5ZStableSeeds.rank 1
end R5Z.Cantor.Queries.LiftRun.Tower
