import R5ZThinFormula

/-! 包括单点的唯一性及可直接用于反向装配的数值判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open Letter (Relative)
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_fixed)
open scoped Ordinal
variable {s t u : Expr} {xs ys : List Piece}

theorem Shape.compare (v : Shape s) (k : Relative s) (z : Shape t) (m : Relative t) :
    expo s ≤ expo t ↔ s.val ≤ t.val := by
  rcases v with p|p
  · obtain ⟨l,d⟩ := z.start
    rw [Shape.one p,p,d];simp [← not_lt]
  rcases z with q|q
  · have y : 0 < expo s := wt_pos (by rw [code_n];exact thin_length p)
    obtain ⟨a,c⟩ := p.start
    rw [Shape.one q,q,c,← not_lt,← not_lt]
    simp [y]
  exact expo_order p k q m

theorem Shape.unique (v : Shape s) (k : Relative s) (z : Shape t) (m : Relative t)
    (h : expo s = expo t) : s = t :=
  Subtype.ext (le_antisymm ((v.compare k z m).mp h.le) ((z.compare m v k).mp h.ge))

theorem total_injective (a : Sorted xs) (b : Sorted ys) (e : total xs = total ys) : xs = ys := by
  obtain ⟨s,v,w⟩ := pack_total xs
  obtain ⟨t,z,u⟩ := pack_total ys
  have f := v.unique ((pack_iff w).mpr a) z ((pack_iff u).mpr b)
    ((formula w).1.trans (e.trans (formula u).1.symm))
  exact pack_injective (w.symm.trans ((congrArg Subtype.val f).trans u))

theorem beta_bound_iff (v : Head s) (z : Shape u) (k : Relative s) (g : Relative u)
    (w : t.val = join s u 1) : Relative t ↔ expo u < epsilonAbove (atom s) := by
  rw [block_bound_iff v z k g w]
  have p : IsPrincipal (· + ·) (epsilonAbove (atom s)) :=
    epsilonAbove_fixed (atom s) ▸ isPrincipal_add_omega0_opow _
  exact ⟨lt_of_le_of_lt le_add_self, p (epsilonAbove_lt _)⟩

theorem lexical_guard_iff (v : Head s) (z : Shape u) (k : Relative s) (g : Relative u)
    (w : t.val = join s u 1) : u.val < t.val ↔ u.val < s.val ++ [4] :=
  ⟨fun h => h.trans (upper_four z w),fun h =>
    ((block_relative v z w).mp (reverse_relative v z k g h w)).2.2⟩

theorem index_bound (v : Head s) (z : Shape u) (k : Relative s) (g : Relative u)
    (w : t.val = join s u 1) : u.val < t.val ↔ atom s + expo u < epsilonAbove (atom s) := by
  rw [← block_bound_iff v z k g w,block_relative v z w,and_iff_right k,and_iff_right g]
end R5Z.Thin
