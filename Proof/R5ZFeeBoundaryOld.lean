import R5ZFeeBoundaryStar
/-! 与高位首败同时发生的同列树首差只能来自较早的长周期。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

def Old (A : Table) (q d X : ℕ) := ∀ ⦃x L⦄, 2 ≤ x → d ≤ L → x+L ≤ q →
  col A x = col A (x+L) → A.BelowCol (x+L) X →
  rows A (x+L+1) (endpoint A (x+L)) ≤ run A x L (x+1) (endpoint A x)

theorem short_root (t : q < d+2) : Old A q d n := by intro x L l b u;omega

theorem through (o : A.Ordered) (w : FirstFrom A 2 q d j) (b : A g q (q+d))
    (p : Old A q d (j+d)) : Through A (j+d) := by
  intro x L i l e a h r
  have eq := le_antisymm h (w.time l r)
  have d0 := w.short l r eq
  have a0 := a.left
  have m := w.within o
  have y : x+L ≤ q := by
    by_contra! s
    rcases le_or_gt (x+L) (q+d) with u|u
    · obtain ⟨H,t⟩ := interval o (.inr (show A.BelowCol q (q+d) from ⟨_,b⟩)) s u
      have v : A H q x := by change col A x H q;rw [e];exact t
      have := Table.lt v;omega
    obtain ⟨H,t⟩ := w.all_inside o b u (a0.le.trans h)
    have v : A H (q+d) x := by change col A x H (q+d);rw [e];exact t
    have := Table.lt v;omega
  exact clear_pair o a (p l d0 y e (eq ▸ a)) r

/-- 真后文仍按原价读取。只比较后树有严格晚于 X 的后裔的那些同列根。 -/
def Suffix (A : Table) (X : ℕ) := ∀ ⦃x L⦄, 2 ≤ x → 0 < L → x+L < A.n → col A x = col A (x+L) →
  X+1 < endpoint A (x+L) →
  rows A (x+L+1) (endpoint A (x+L)) ≤ run A x L (x+1) (endpoint A x)

theorem finish (o : A.Ordered) (w : Through A n) (t : Suffix A n) : Closed A := by
  intro x L i l e a h
  rcases le_or_gt (i+L) n with b|b
  · exact w l e a b h
  have u := (over_root h).2
  have k := ((block o u).span _).mp a
  exact clear_pair o a (t l h.width u e (by omega)) h

theorem terminal (o : A.Ordered) (t : A.n ≤ n+1) : Suffix A n := by
  intro x L _ _ u _ v
  exact (v.not_ge ((block o u).bound.trans t)).elim
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
