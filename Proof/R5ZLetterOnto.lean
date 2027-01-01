import R5ZLetterSeed

/-! 任一标准 ε 词有且仅有一个相对许可的强代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open scoped Ordinal
variable {A : Table} {α : Ordinal.{0}} {x : ℕ} {g : Addr} {s : Expr}

theorem above_one (e : ω ^ α = α) : 1 < α := by
  have v := (opow_pos α omega0_pos).trans_eq e
  rcases (Order.one_le_iff_ne_zero.mpr v.ne').eq_or_lt with a|a
  · rw [← a,opow_one] at e; exact (one_lt_omega0.ne e.symm).elim
  exact a

theorem low_bound (p : A.Peak x g 1) (u : Domain A) (w : A.n = x+1)
    (f : ¬High p.down x) (e : ω ^ α = α) (b : α < wt 1 A) : α ≤ wt 1 (A.take x) := by
  by_contra! z
  have link := one_link u.upper u.link
  have seam := one_down u.upper u.link p le_rfl
  have h : IsPrincipal (· + ·) α := e ▸ isPrincipal_add_omega0_opow _
  have m (n : ℕ) : wt 1 (term p n) < α := by
    induction n with
    | zero => rwa [term_zero]
    | succ n ih =>
      rw [wt_tower p Nat.one_pos u.cross (fun ⦃_⦄ t y => link t (y.trans p.bound))
        (fun r => low_peak seam f r)]
      apply lt_of_le_of_lt (mul_le_mul_left (right_le_opow _ one_lt_omega0) _)
      rw [← opow_add]
      exact ((isNormal_opow one_lt_omega0).strictMono (h z ih)).trans_eq e
  rw [wt_limit p w le_rfl] at b
  exact b.not_ge (Ordinal.iSup_le fun n => (m n).le)

theorem descend (e : ω ^ α = α) (u : Domain A) (b : α ≤ wt 1 A) :
    ∃ B, Domain B ∧ wt 1 B = α := by
  induction A using (wf 1).induction with
  | h A ih =>
    rcases b.eq_or_lt with b|b
    · exact ⟨A,u,b.symm⟩
    have a := u.wide
    obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
    have l : 1 < x := by omega
    have z := one_link u.upper u.link l (by omega)
    obtain ⟨g,i,p⟩ := (split_last A x).resolve_left (fun t => t z)
    have y := u.cross.active p le_rfl z
    by_cases f : High p.down x
    · rw [wt_limit p w y,Ordinal.lt_iSup_iff] at b
      obtain ⟨n,t⟩ := b
      have r := term_step p w y (n+1)
      refine ih _ r ⟨r.goes.ordered u.ordered,?_,u.attached.next p y _,high_terms u.upper p y f _,
        term_valid u p y _⟩ (t.trans (term_inc p y n)).le
      rw [term_n,border,Nat.succ_mul];have := p.left;omega
    have hi : i = 1 := by
      rcases y.eq_or_lt with q|q
      · exact q.symm
      obtain ⟨h,j,t,k,m⟩ := u.upper q (p.left.trans p.bound)
      exact (f ⟨_,_,(p.left_iff (lt t)).mpr t,k,m⟩).elim
    subst i
    have d := low_bound p u w f e b
    have k : 2 < x := by
      by_contra! t
      obtain rfl : x = 2 := by omega
      have r : wt 1 (A.take 2) = 1 := by
        rw [wt_blank (by rw [take_n,w];decide : (A.take 2).n = 1+1) le_rfl
          (fun a t => a.not_gt (lt t)),wt_empty (by rw [take_n];omega)]
        simp
      exact (above_one e).not_ge (d.trans_eq r)
    refine ih _ (.take w l.le) ⟨u.ordered.take _,by rw [take_n];omega,u.attached.take _,?_,
      trim u.valid _⟩ d
    intro j t m
    rw [take_n] at m
    obtain ⟨h,i,r,y,q⟩ := u.upper t (lt_min_iff.mp m).2
    exact ⟨h,i,take_bit.mpr ⟨(lt_min_iff.mp m).1,r⟩,y,q⟩

theorem representative (e : ω ^ rank s = rank s) :
    ∃! t, Strong t ∧ Relative t ∧ rank t = rank s := by
  obtain ⟨A,u,b⟩ := cofinal s
  obtain ⟨B,v,f⟩ := descend e u b.le
  obtain ⟨t,rfl⟩ := v.ordered.represent
  have y := (code_rank t).symm.trans (v.weight.trans f)
  refine ⟨t,⟨v.strong,v.valid,y⟩,?_⟩
  rintro w ⟨r,q,d⟩
  exact unique r.toThin q v.strong.toThin v.valid (d.trans y.symm)

theorem epsilon_iff : Epsilon s ↔ ∃! t, Strong t ∧ Relative t ∧ normal t = s := by
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨t,⟨u,p,b⟩,m⟩ := representative e
    refine ⟨_,⟨u,p,(normal_iff _ _).mpr ⟨g,b.symm⟩⟩,?_⟩
    rintro w ⟨v,q,rfl⟩
    exact m _ ⟨v,q,(spec _).2.1.symm⟩
  rintro ⟨_,⟨v,_,rfl⟩,_⟩
  exact v.image

noncomputable def normalEquiv : {s : Expr // Strong s ∧ Relative s} ≃ {s : Expr // Epsilon s} where
  toFun s := ⟨normal s.val,s.property.1.image⟩
  invFun s := ⟨(epsilon_iff.mp s.property).choose,(epsilon_iff.mp s.property).choose_spec.1.1,
    (epsilon_iff.mp s.property).choose_spec.1.2.1⟩
  left_inv s := Subtype.ext ((epsilon_iff.mp s.property.1.image).choose_spec.2 _
    ⟨s.property.1,s.property.2,rfl⟩).symm
  right_inv s := Subtype.ext (epsilon_iff.mp s.property).choose_spec.1.2.2

theorem normalEquiv_order (u v : {s : Expr // Strong s ∧ Relative s}) :
    Dynamics.Lex (normalEquiv u).val (normalEquiv v).val ↔ Dynamics.Lex u.val v.val :=
  normal_order u.property.1.toThin u.property.2 v.property.1.toThin v.property.2
end R5Z.Letter
