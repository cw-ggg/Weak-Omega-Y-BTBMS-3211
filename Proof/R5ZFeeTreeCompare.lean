import R5ZFeeTreeNumber
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
variable {s t : Expr} {A : Table} {x y k i j d : ℕ}

theorem inside (l : x < len s) : x < endpoint (code s) x ∧ endpoint (code s) x ≤ len s := by
  have a := block (code_order _) (l.trans_eq (code_n _).symm)
  exact ⟨a.nonempty,a.bound.trans_eq (code_n _)⟩

theorem grows (e : col (code s) x = col (code s) (x+d)) (z : 0 < x)
    (a : (code s).BelowCol (x+d) (i+d)) (o : (code s).Over x d i) : tree s x < tree s (x+d) := by
  obtain ⟨pre,h⟩ := over_num e z o
  have b := (over_root o).2.trans_eq (code_n _)
  have c : x < len s := by omega
  have l := o.start
  have u := ((block (code_order _) (over_root o).2).span _).mp a
  have v := size b
  have w := size c
  have f (k : ℕ) (t : k < (tree s x).length) (r : x+k < i) :
      (tree s x)[k] = (tree s (x+d))[k]'(by omega) := by
    rw [at_tree,at_tree,show x+d+k = x+k+d by omega];exact pre _ (by omega) r
  rw [List.lt_iff_exists]
  by_cases g : i < endpoint (code s) x
  · refine .inr ⟨i-x,by omega,by omega,fun k t => f k (by omega) (by omega),?_⟩
    rw [at_tree,at_tree,show x+(i-x) = i by omega,show x+d+(i-x) = i+d by omega];exact h
  refine .inl ⟨?_,by omega⟩
  apply List.ext_getElem (by rw [List.length_take];omega)
  intro k t _
  rw [List.getElem_take];exact f k t (by omega)

theorem stopped (l : x < len s) (b : endpoint (code s) x < len s) :
    num s.val (endpoint (code s) x) ≤ num s.val x := by
  have r := block (code_order _) (l.trans_eq (code_n _).symm)
  by_contra! h
  have u := under_digits r.nonempty b (by
    intro j a c
    rcases c.eq_or_lt with rfl|c
    · exact h
    exact larger ((r.span j).mpr ⟨a,c⟩))
  exact lt_irrefl _ ((r.span _).mp u).2

theorem witness (e : col (code s) x = col (code s) (x+d)) (z : 0 < x) (w : 0 < d)
    (b : x+d < len s) (o : tree s x < tree s (x+d)) :
    ∃ i, (code s).BelowCol (x+d) (i+d) ∧ (code s).Over x d i := by
  have c : x < len s := by omega
  have r := block (code_order _) (b.trans_eq (code_n _).symm)
  have y := inside b
  have u := inside c
  have v := size b
  have h := size c
  have root := equal_root e z b
  have g : ∃ k, k ≤ (tree s x).length ∧ k < (tree s (x+d)).length ∧
      (∀ t, t < k → num s.val (x+t) = num s.val (x+d+t)) ∧
      num s.val (x+k) < num s.val (x+d+k) := by
    rcases List.lt_iff_exists.mp o with ⟨p,l⟩|⟨k,a,a',p,l⟩
    · refine ⟨_,le_rfl,l,?_,?_⟩
      · intro t b'
        have a := List.getElem_of_eq p b'
        rw [List.getElem_take,at_tree,at_tree] at a;exact a
      rw [show x+(tree s x).length = endpoint (code s) x by omega]
      exact (stopped c (by omega)).trans_lt (root.trans_lt (larger ((r.span _).mpr ⟨by omega,by omega⟩)))
    rw [at_tree,at_tree] at l
    refine ⟨k,a.le,a',?_,l⟩
    intro t ht
    have z' := p t ht
    rw [at_tree,at_tree] at z';exact z'
  obtain ⟨k,a,a',p,l⟩ := g
  have t : x < x+k := by
    by_contra! f
    obtain rfl : k = 0 := by omega
    exact root.not_lt l
  refine ⟨x+k,(r.span _).mpr ⟨by omega,by omega⟩,num_over e z t w (by omega) ?_ ?_⟩
  · intro j q m
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
    have b0 := p i (by omega)
    rw [show x+d+i = x+i+d by omega] at b0;exact b0
  rw [show x+k+d = x+d+k by omega];exact l

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
