import R5ZHZYMountainSeeds
/-! 上界只取普通物理图上的局部切割为前提。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYMountain
open R5ZFullPairRank
open R5PointAnchor (child smaller)
open R5TriProbe (R)
open R5ZYLiftPosition (weak point)
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native OneY.Normalization
open OmegaY.Normalization.Bridge (y_pos)
noncomputable section

def grid (k n : ℕ) := child (child (dst k true) (n-1+1)) n

theorem integer_grid (k n : ℕ) : Cover (k+1) (power (k+2) n) (grid k n) :=
  power_cover (rows _ _ _) (by omega)

theorem grid_lt (k n : ℕ) : R (grid k n) < R (dst k true) :=
  (smaller (slot_live k (n-1)).ne n).trans (smaller (live k true).ne _)

theorem bare_grid (n : ℕ) : Cover 1 (Copy.t false n) (child (dst 0 false) (n+1)) :=
  bare_cover (bare_rows _ _)

theorem integer (cut : CutLaw) (k : ℕ) : seedRank (k+3) ≤ R (dst k true) := by
  have h : seedRank (k+3) = rank (ZeroY.Expr.seed (k+3)) := y_pos (seedWord _)
  rw [h]
  apply rank_le_of_children
  intro t a
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp a
  exact ((integer_grid k n).bound cut).trans_lt (grid_lt k n)

theorem diagonal (cut : CutLaw) (k : ℕ) : OmegaY.PTO.rho (weak (k+2)) ≤ R (dst k true) := by
  rw [Height.position]
  exact integer cut k

theorem bare (cut : CutLaw) : rank (Copy.w false) ≤ R (dst 0 false) := by
  apply rank_le_of_children
  intro t a
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp a
  exact ((bare_grid n).bound cut).trans_lt (smaller (live 0 false).ne _)

theorem weak_bare (cut : CutLaw) : OmegaY.PTO.rho (point false) ≤ R (dst 0 false) := by
  have e : (sourceOne false).val = Copy.w false := ZeroY.Expr.ext R5ZYLiftPosition.second.1
  rw [← hzy,e]
  exact bare cut

theorem nine_ten (cut : CutLaw) (p : Bool) :
    OmegaY.PTO.rho (point p) ≤ R (dst 0 p) := by
  cases p
  · exact weak_bare cut
  rw [← index]
  exact integer cut 0
end
end R5ZHZYMountain
