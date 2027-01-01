import R5ZFeeActiveTarget
/-! 目标片同列发出者的前两格及真实私段上界，由原词同胞检查推出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

theorem within_raw (o : B.Ordered) (t : after B y < limit y m h) (l : y < i)
    (k : i < rawStop B y m h) : mirror y m h ≤ records B i := by
  have w := raw_ranges o t
  obtain ⟨u,v,j,b,e⟩ := w.inside l k
  have g := (w.range j).1
  rcases b.eq_or_lt with rfl|a
  · exact g.starts.ge
  exact g.starts.symm.trans_le (record_above_root ((g.span _).mpr ⟨a,e⟩)).le

theorem Cut.span (c : Cut B C X) (o : B.Ordered) (a : X < B.n) (b : X < C.n)
    (l : X ≤ y + spanLength B y m h) : X ≤ y + spanLength C y m h := by
  by_cases u : X ≤ y+2
  · exact u.trans (Nat.add_le_add_left (le_max_left _ _) _)
  have t : after B y < limit y m h := by
    by_contra n
    simp only [spanLength,mirrors,dif_neg n,unroll,List.flatMap_nil,List.length_nil] at l;omega
  have v := (strict_prefix c.common a.le b.le (by omega : y+2 < X) m h).mp t
  have x : X < rawStop B y m h := by unfold rawStop;unfold spanLength at l;omega
  have z : X < rawStop C y m h := by
    by_contra! e
    have n : y < rawStop C y m h := by unfold rawStop;omega
    have r := within_raw o t n (e.trans_lt x)
    apply (raw_before v (e.trans_lt b)).not_ge
    exact r.trans (e.eq_or_lt.elim (fun k => by rw [k];exact c.last)
      (fun k => (records_before c.common k).le))
  unfold rawStop at z;unfold spanLength;omega

theorem target_before (w : Window A B q d g) (b : B.n = q+d+d+1) (r : C.Ordered)
    (f : First C q d j) (c : Cut B C (j+d)) (s : Forest.Short C q d j) : BeforeLocal B (q+d) := by
  intro x m L h p xp l dy eq t k v u
  have y := old_pair w b xp eq ((over_root u).2)
  have z := (f.within r).1
  obtain ⟨i,e,h0,t0⟩ := c.bad w.ord r f (y.trans z) u
  have a := u.bound_end
  have j0 := f.over.bound_end
  have v0 := c.span w.ord (by omega) j0 (y:=x+L) (m:=m) (h:=h) (by omega)
  have e' : col C x = col C (x+L) := by
    rw [← c.common.colEq (xp.trans z),← c.common.colEq (y.trans z)];exact eq
  have t' := (strict_prefix c.common (by omega) j0.le (by omega : x+2 < j+d) m h).mp t
  exact s.twins (issuer_before c.common (xp.trans z) p) l (direct_prefix c.common (y.trans z) dy)
    e' t' i (by omega) (pending_over f h0) h0
end
end R5Z.Fee.Pieces.Forest.Active
