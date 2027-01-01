import R5ZFullPairRankCopy
import OneY.PairPTO.Geometric
/-! 底层保留双倍刻度。上层只在不同列间读第零行，不缩放上层对角线。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
variable {n m x y c u k j b : ℕ} {D E F : Scores} {f g : ℕ → ℕ} {t v : ZeroY.Expr}

def High (n : ℕ) (D E : Scores) (f : ℕ → ℕ) := ∀ ⦃x y⦄, x < y → y < n →
  D 1 x y ≤ 1 ∧ (0 < D 1 x y → 0 < E 1 (f x) (f y))

theorem High.copy (a : High n D E f) (cu : c < u) (un : u < n) (hk : k < 2)
    (pj : k = 1 → j = 0) (tr : Scale.Transition 2 n c u k b E F f g) :
    High (n+(u-c)) (Scores.copy D c u k j) F g := by
  have old (z) (l : u ≤ z) (r : z < n+(u-c)) : ∃ w, c ≤ w ∧ w < n ∧ z = Price.old c u w := by
    refine ⟨z-(u-c),by omega,by omega,?_⟩
    rw [Price.old_of_ge (by omega : c ≤ z-(u-c))];omega
  have same (x y) (xy : x < y) (yn : y < n) :
      Scores.copy D c u k j 1 (Price.old c u x) (Price.old c u y) ≤ 1 ∧
      (0 < Scores.copy D c u k j 1 (Price.old c u x) (Price.old c u y) →
        0 < F 1 (g (Price.old c u x)) (g (Price.old c u y))) := by
    unfold Scores.copy
    rw [Score.copy_old cu xy.le, tr.old (by decide : 1 < 2) xy.le yn,
        Score.updated_above (by omega : k ≤ 1), Score.updated_above (by omega : k ≤ 1)]
    exact a xy yn
  intro x y xy yn
  by_cases yu : y < u
  · unfold Scores.copy
    rw [Score.copy_internal yu,tr.input (by decide : 1 < 2) xy.le yu]
    exact a xy (yu.trans un)
  obtain ⟨w,cw,wn,rfl⟩ := old _ (by omega : u ≤ y) yn
  by_cases xc : x < c
  · have r := same x w (xc.trans_le cw) wn
    rw [Price.old_of_lt xc] at r;exact r
  by_cases xu : x < u
  · have cap : Score.cap (D 1) u k j 1 = 0 := by
      unfold Score.cap;split_ifs <;> omega
    simp [Scores.copy,Score.copy_cross cu (Nat.le_of_not_lt xc) xu cw,Score.seam,cap]
  obtain ⟨z,cz,zn,rfl⟩ := old _ (by omega : u ≤ x) (xy.trans yn)
  rw [Price.old_of_ge cz,Price.old_of_ge cw] at xy
  exact same z w (by omega) wn

def actual (k j : ℕ) := if k = 0 then 2+2*j else 0

theorem lower (tr : Scale.Transition 2 n c u k (actual k j) E F f g) :
    Scale.Transition 1 n c u k (2+2*j) E F f g := by
  refine ⟨tr.increasing,fun h => tr.input (by omega),fun h => tr.old (by omega),?_⟩
  intro i x y hi cx xu cy yn
  rw [tr.cross (by omega : i < 2) cx xu cy yn]
  by_cases z : k = 0
  · rw [actual,if_pos z]
  simp only [Score.seam,Score.cap,if_pos (by omega : i < k)]

abbrev Top (n : ℕ) (D : Scores) (f : ℕ → ℕ) (t : ZeroY.Expr) := High n D (scores (word t)) f

theorem Top.keep (a : Top n D f t) (h : m ≤ n) (pre : (word t).row.AgreesBelow (word v).row x)
    (l : ∀ ⦃i⦄, i < m → f i < x) : Top m D f v := by
  intro i r ir hr
  rw [←score_agrees pre (l hr) 1]
  exact a ir (hr.trans_le h)
end R5ZBareClock
