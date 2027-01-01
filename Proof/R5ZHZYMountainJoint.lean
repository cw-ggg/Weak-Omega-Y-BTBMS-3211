import R5ZHZYMountain
import R5ZHZYCut
/-! 两侧接口在物理编码上定义相等。以下上界不再有切割前提。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYMountain.Joint
open R5ZFullPairRank (dst target raw)
open R5ZYLiftPosition (weak point b)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OneY.PairPTO (seedRank)

theorem local_cut : CutLaw := R5ZHZYCut.law

theorem seeds (k : ℕ) : seedRank (k+3) ≤ R (dst k true) := integer local_cut k

theorem upper (k : ℕ) : rho (weak (k+2)) ≤ R (dst k true) := diagonal local_cut k

theorem bare : OneY.Normalization.rank (R5ZFullPairRank.Copy.w false) ≤ R (dst 0 false) :=
  R5ZHZYMountain.bare local_cut

theorem pair (p : Bool) : rho (point p) ≤ R (dst 0 p) := nine_ten local_cut p

theorem remaining (k : ℕ) : R5Translator.EqualRank (b (k+2)) (target k true) ↔
    R (dst k true) ≤ seedRank (k+3) := by
  rw [R5ZFullPairRank.Height.diagonal_iff]
  exact ⟨fun h => h.ge,fun h => le_antisymm (seeds k) h⟩

theorem remaining_bare : R5Translator.EqualRank [1,3,9] (target 0 false) ↔
    R (dst 0 false) ≤ rho (point false) := by
  rw [R5ZFullPairRank.eq_iff (s:=point false) (w:=[1,3,9]) (R5ZYLiftPosition.point_word false) (raw 0 false)]
  exact ⟨fun h => h.ge,fun h => le_antisymm (pair false) h⟩
end R5ZHZYMountain.Joint
