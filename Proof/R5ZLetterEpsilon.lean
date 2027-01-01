import R5ZLetterHigh

/-! 非底强词的原生秩都是 ε 数。无标准性前提。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open scoped Ordinal
variable {s : Expr} {A : Table} {x a : ℕ} {h : Addr}

theorem upper_fixed (w : 2 < A.n) (c : Cross A 1 1) (v : A G 0 1) (u : Upper A) :
    ω ^ wt 1 A = wt 1 A := by
  induction A using (wf 1).induction with
  | h A ih =>
    obtain ⟨x,b⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
    have x1 : 1 < x := by omega
    have link := one_link u v
    have z := link x1 (by omega)
    obtain ⟨g,a,p⟩ := (split_last A x).resolve_left (fun e => e z)
    have l := c.active p le_rfl z
    have seam := one_down u v p l
    apply le_antisymm _ (right_le_opow _ one_lt_omega0)
    rw [wt_limit p b l,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    apply le_trans _ (Ordinal.le_iSup _ (n+1))
    by_cases f : High p.down x
    · apply ((isNormal_opow one_lt_omega0).monotone (term_inc p l n).le).trans
      apply le_of_eq
      apply ih _ (term_step p b l (n+1)) _ (c.next p l _) ((term_pre p _ x1).mpr v)
        (high_terms u p l f _)
      rw [term_n,border,Nat.succ_mul];have := p.left;omega
    have e : a = 1 := by
      rcases l.eq_or_lt with y|y
      · exact y.symm
      obtain ⟨h,i,t,k,m⟩ := u y (p.left.trans p.bound)
      exact (f ⟨_,_,(p.left_iff (lt t)).mpr t,k,m⟩).elim
    subst a
    rw [wt_tower p Nat.one_pos c (fun ⦃i⦄ t y => link t (y.trans p.bound))
      (fun r => low_peak seam f r)]
    exact Ordinal.le_mul_right _ (wt_pos (by rw [take_n];omega))

theorem root_power (v : 0 < A.n) (t : Attached A 0 1) : A.rho = ω ^ wt 1 A := by
  have z : wt 0 (A.take 1) = 1 := by
    rw [wt_blank (by rw [take_n,min_eq_left v] : (A.take 1).n = 0+1) le_rfl
      (fun _ b => Nat.not_lt_zero _ (lt b)),wt_empty (by rw [take_n];omega)]
    simp
  rw [← wt_all,wt_power (cross_zero _ _) Nat.one_pos t,z,one_mul]

theorem Thin.power (u : Thin s) : rank s = ω ^ wt 1 (code s) := by
  have f := u.pre (by decide : 1 < 2) |>.mpr (base_peak 0).bit
  rw [← code_rank];exact root_power (Nat.zero_lt_of_lt (bound f)) u.attached

theorem Strong.fixed (u : Strong s) : ω ^ rank s = rank s := by
  have r := upper_fixed (A:=code s) (by rw [code_n];exact u.wide) u.cross
    ((u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit) u.upper
  rw [u.power,r,r]

def Epsilon (s : Expr) := Generated s ∧ ω ^ rank s = rank s

theorem Strong.image (u : Strong s) : Epsilon (normal s) :=
  ⟨(spec s).1,by rw [(spec s).2.1,u.fixed]⟩
end R5Z.Letter
