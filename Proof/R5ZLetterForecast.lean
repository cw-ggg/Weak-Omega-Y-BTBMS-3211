import R5ZLetterOpen

/-! 从 1 出发的原生返回给出局部秩的严格界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open scoped Ordinal
variable {A B : Table} {x j a : ℕ} {s : Expr}

theorem slide_weight (l : 1 ≤ j) (c : Cross A 1 1) (q : Cross B j 1) (w : B.n = x+(j-1))
    (v : x ≤ A.n) (m : A.Slide B 1 (j-1) x) : wt j B ≤ wt 1 (A.take x) := by
  apply Maps.le q (d:=j) (e:=1) (c.take x) (by rw [take_n];omega)
  · intro g i k b c z
    have y := m.reflect (h:=g.map (mv j 1)) (i:=mv j 1 i) (j:=mv j 1 k)
    have f := b.trans (lt z).le
    have t : mv j 1 k < x := by unfold mv;split <;> omega
    refine take_bit.mpr ⟨t,y t ?_⟩
    rw [mv_unshift l b,mv_unshift l f,mv_slide_rev q z b l];exact z

theorem compare_forecast (u : Thin s) (q : Relative s) (l : 1 < j)
    (o : B.Ordered) (w : B.n = (code s).n) (k : Same B (code s) (j+1))
    (m : (code s).Slide B 1 (j-1) (B.n-(j-1))) : (code s).rho ≤ B.rho := by
  rcases first_difference (code s) B B.n with e|⟨i,t,r,d⟩
  · exact (congrArg Table.rho (e.eq w.symm rfl)).le
  have h : j < i := by
    by_contra! z
    exact d.elim (fun a => a.2 (k.symm.match_col (Nat.lt_succ_of_le z) _)) (fun a => a.2 (k.match_col (Nat.lt_succ_of_le z) _))
  rcases d with d|d
  · obtain ⟨F,P,a,v⟩ := (code_order s).rise (by omega : 0 < i) (by omega)
    have p := v.below (((take_same B _).restrict (Nat.le_succ _)).trans r.symm)
      (Short.change_right d (take_same B _)) (o.take _) (min_eq_left t)
    exact ((u.reached q (by omega) v).trans p).le.trans (take_le _ _)
  have e : i-(j-1)+(j-1) = i := by omega
  exact (q le_rfl (show (code s).Over 1 (j-1) (i-(j-1)) from
    ⟨by omega,by omega,B,m.restrict (by omega),by rw [e];exact r.symm,by rwa [e]⟩)).elim

theorem forecast (u : Thin s) (q : Relative s) (l : 1 < j) (b : j < (code s).n) :
    ∃ B, B.Ordered ∧ B.n = (code s).n ∧ B.Same (code s) (j+1) ∧
      (code s).Slide B 1 (j-1) (B.n-(j-1)) ∧ Attached B 0 1 ∧ wt 1 (code s) ≤ wt 1 B := by
  have a : Anchor (code s) (code s) 1 (j-1) := by
    refine ⟨.refl _ _,?_,fun _ _ _ => ⟨rfl,.inr (.inl (code_order _))⟩⟩
    rw [Nat.add_sub_of_le l.le]
    intro g i t
    exact (u.attached (Nat.zero_le _) t le_rfl (by omega)).trans
      (u.attached (Nat.zero_le _) t l.le b).symm
  obtain ⟨B,w,k,m,o⟩ := a.extend (by omega : 1 ≤ (code s).n-j)
  rw [Nat.add_sub_of_le l.le] at k
  have v : B.n = (code s).n := by omega
  have h := o (code_order _) (code_order _)
  rw [show (code s).n-j+1 = B.n-(j-1) by omega] at m
  have z : Attached B 0 1 := by
    intro g i y t r d e
    rcases lt_or_ge y j with f|f
    · exact (k (by omega : y < j+1)).trans (u.attached t r d (by omega))
    have p := m.late (by omega : y-(j-1) < B.n-(j-1)) (by omega) r (h:=g)
    rw [show y-(j-1)+(j-1) = y by omega] at p
    exact p.trans (u.attached t r (by omega) (by omega))
  have y := compare_forecast u q l h v k m
  rw [root_power (by omega) u.attached,root_power (by omega) z] at y
  exact ⟨B,h,v,k,m,z,(isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp y⟩
end R5Z.Letter
