import R5ZFeeActiveRaise
/-! 星号片至首败为止与原表比较。任何较早同胞的失败都可推至原表首败列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

structure Cut (B C : Table) (X : ℕ) : Prop where
  common : B.Same C X
  last : records B X ≤ records C X
  strict : X+1 < B.n → records B X < records C X

theorem star_cut (f : First C q d j) (r : C.Ordered) (p : A.Peak (q+d) H q)
    (v : Virtual p B) (t : C.Same p.down (q+d+1)) (b : B.n = q+d+d+1) : Cut B C (j+d) := by
  obtain ⟨s,e⟩ := star_compare f r v t
  refine ⟨s,?_,fun _ => record_lt s (star_strict f v t (by omega))⟩
  by_cases y : Agree (col B (j+d)) (col C (j+d)) (j+d)
  · exact (record_eq y).le
  exact (record_lt s ⟨e,y⟩).le

theorem Cut.bad (o : B.Ordered) (r : C.Ordered) (f : First C q d j)
    (c : Cut B C (j+d)) (l : x+L < j+d) (u : B.Over x L k) :
    ∃ i, i+L = j+d ∧ C.Over x L i ∧ i ≤ k := by
  have w := u.width
  have t := u.bound_end
  have a : j+d ≤ k+L := by
    by_contra! h
    exact h.not_ge (f.time (u.change (c.common.symm.restrict h)))
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le' (show L ≤ j+d by omega)
  have rt := (over_root u).1
  have y : C.Return x (x+L) := by
    intro h k z
    exact (c.common (by omega : x < j+d)).symm.trans ((rt z).trans (c.common l))
  obtain ⟨_,_,p,s⟩ := (over_iff o rt w).mp u
  refine ⟨i,e.symm,(over_iff r y w).mpr ⟨by omega,by have := f.over.bound_end;omega,?_,?_⟩,by omega⟩
  · intro m l h
    rw [← records_before c.common (by omega : m+L < j+d),← records_before c.common (by omega : m < j+d)]
    exact p _ l (by omega)
  rw [← records_before c.common (by omega : i < j+d),← e]
  rcases (show i ≤ k by omega).eq_or_lt with rfl|v
  · exact s.trans_le (by rw [← e];exact c.last)
  rw [← p i (by omega) v,← e]
  exact c.strict (by omega)

variable (w : Window A B q d g) (b : B.n = q+d+d+1)
include w b

theorem old_pair (xp : x < q+d) (e : col B x = col B y) (l : y < B.n) : y < q+d := by
  by_contra! r
  rcases r.eq_or_lt with rfl|r
  · have v : B g q x := by change col B x g q;rw [e];exact w.top.bit
    exact w.last.last (Table.lt v) xp (by rw [e];intro h i _;rfl)
  obtain ⟨h,u⟩ := after_root w b r l
  have v : B h (q+d) x := by change col B x h (q+d);rw [e];exact u
  exact xp.not_ge (Table.lt v).le

theorem target_returns (r : C.Ordered) (f : First C q d j) (a : C g q (q+d))
    (c : Cut B C (j+d)) (k0 : Local B (q+d)) (old : Returns C) : Returns B := by
  apply to_returns w.ord
  intro x L k p sub u
  have xp : x < q+d := lt_of_not_ge fun h => k0 h u
  have n := u.bound_end
  have y := old_pair w b xp (record_same (p.equal w.ord)) ((over_root u).2)
  have z := (f.within r).1
  obtain ⟨i,t,m,l⟩ := c.bad w.ord r f (y.trans z) u
  have atX := interval w.ord (.inr sub) (y.trans z) (show j+d ≤ k+L by omega)
  have y0 := atX.chain (after_root w b z (by omega)) y
  have yX : C.BelowCol (x+L) (j+d) :=
    (show C.BelowCol (x+L) (q+d) from ⟨_,(c.common z).mp y0.choose_spec⟩).trans (f.branch r ⟨_,a⟩)
  have e := p.prefix c.common (by omega) f.over.bound_end.le w.ord r (by have := u.width;omega) (y.trans z)
  exact e.clear r old u.width yX i t.le m
end
end R5Z.Fee.Pieces.Forest.Active
