import R5ZFeeBoundaryResult
/-! 同时越界的旧同列对只能查至一周期，且起点严格在相对根以后。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

theorem one_period (o : A.Ordered) (e : col A x = col A (x+L)) (a : A.BelowCol (x+L) (i+L))
    (t : A.Over x L i) : i ≤ x+L := by
  by_contra! v
  have l := t.width
  have b := interval o (.inr a) (show x+L < x+L+L by omega) (by omega)
  obtain ⟨h,r⟩ := (below_shift t.prior (show x < x+L by omega) v).mp b
  have u : A h x x := by change col A x h x;rw [e];exact r
  exact lt_irrefl _ (Table.lt u)

def Edge (A : Table) (q d X : ℕ) := ∀ ⦃x L i⦄, 2 < x → d < L → x+L ≤ q → i ≤ x+L → i+L = X →
  col A x = col A (x+L) → A.BelowCol (x+L) X →
  (∀ k, x < k → k < i → records A (k+L) = (records A k).map (moved x L)) →
  records A X ≤ (records A i).map (moved x L)

theorem free (l : q+q < n+3) : Edge A q d n := by intro x L i b _ p t e;omega

theorem edge_iff (o : A.Ordered) (w : FirstFrom A 2 q d j) (b : A g q (q+d)) (p : publicAt A q) :
    Edge A q d (j+d) ↔ Through A (j+d) := by
  constructor
  · intro t x L i l e a h r
    have eq := le_antisymm h (w.time l r)
    have a0 := a.left
    have d0 := w.short l r eq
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
    have z := r.width
    have u := one_period o e a r
    have k : 2 < x := by
      by_contra! s
      obtain rfl : x = 2 := by omega
      have pa := p.resolve_left (by omega)
      obtain ⟨g,v⟩ := interval o (.inr (show A.BelowCol 2 q from ⟨_,pa⟩)) (by omega : 2 < 2+L) y
      have f : A g 2 2 := by change col A 2 g 2;rw [e];exact v
      exact lt_irrefl _ (Table.lt f)
    obtain ⟨_,_,pre,lt⟩ := (over_iff o (over_root r).1 z).mp r
    rw [eq] at lt
    exact lt.not_ge (t k (by omega) y u eq e (eq ▸ a) pre)
  intro t x L i l d0 y u eq e a pre
  by_contra! v
  have z := w.over.bound_end
  have m := w.within o
  have ret : A.Return x (x+L) := by intro h k _;rw [e]
  rw [← eq] at v a
  exact t l.le e a eq.le ((over_iff o ret (by omega)).mpr ⟨by omega,by omega,pre,v⟩)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
