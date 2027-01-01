import R5ZLetterForecast

/-! 相对薄词若秩为 ε 数，则在第二位以后不含 2、3。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open scoped Ordinal
variable {A B : Table} {x i j a : ℕ} {s : Expr} {g : Addr} {α β γ : Ordinal.{0}}

theorem after_low (o : A.Ordered) (p : A.Peak j G a) (k : j ≤ x) (l₀ : a ≤ i) (u : i < j)
    (z : A g i x) : g = G ∧ i ≤ a := by
  have e : A g i j := by
    rcases k.eq_or_lt with rfl|l
    · exact z
    by_contra f
    obtain ⟨t,h,v,b,y,m⟩ := o l u z f
    have r := ((p.high y).1.antisymm (minG y))
    have := (p.high y).2 r
    omega
  have b := (p.high e).1.antisymm (minG e)
  exact ⟨b,(p.high e).2 b⟩

theorem epsilon_mul (f : ω ^ α = α) (v : β < α) (t : γ < α) : β * ω ^ γ < α := by
  have h : IsPrincipal (· + ·) α := f ▸ isPrincipal_add_omega0_opow _
  apply lt_of_le_of_lt (mul_le_mul_left (right_le_opow _ one_lt_omega0) _)
  rw [← opow_add]
  exact ((isNormal_opow one_lt_omega0).strictMono (h v t)).trans_eq f

theorem forecast_cut (u : Thin s) (q : Relative s) (e : ω ^ wt 1 (code s) = wt 1 (code s))
    (l : 1 < j) (p : (code s).Peak j G a) (r : a ≤ 1)
    (link : a = 1 → Linked (code s) 1 (code s).n) : False := by
  have b := p.bound
  obtain ⟨C,o,w,k,m,t,f⟩ := forecast u q l b
  have c : Cross C 1 1 := fun ⦃_ _ _⦄ h d z =>
    ⟨((t (Nat.zero_le _) h d (bound z)).mp z).1,Nat.one_pos⟩
  have y : C.Peak j G a := p.transport (fun {_ _} => (k (Nat.lt_succ_self _)).symm)
  have cj : Cross C j 1 := by
    intro g i z h d v
    rcases lt_or_ge i 1 with a'|a'
    · exact c a' (by omega) v
    exact ⟨(after_low o y d (r.trans a') h v).1,Nat.one_pos⟩
  have hi : wt j C < wt 1 (code s) :=
    (slide_weight l.le u.cross cj (by omega) (by omega) m).trans_lt (wt_take (by omega) (by omega))
  have lo : wt 1 (C.take j) < wt 1 (code s) := by
    rw [(k.restrict (Nat.le_succ _)).cuts (by omega) b.le]
    exact wt_take l.le b
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
  · have d : Separate C 1 j := by
      intro g i x v z r h
      have := (after_low o y r (Nat.zero_le _) z h).2
      omega
    have add : IsPrincipal (· + ·) (wt 1 (code s)) := e ▸ isPrincipal_add_omega0_opow _
    exact f.not_gt ((wt_add c l.le d).trans_lt (add lo hi))
  have d : Attached C 1 j := by
    intro g i x v z r h
    refine ⟨fun g' => ⟨(after_low o y r v z g').1,
      le_antisymm (after_low o y r v z g').2 v⟩,?_⟩
    rintro ⟨rfl,rfl⟩
    rcases r.eq_or_lt with rfl|r
    · exact y.bit
    have d := m.carry (by omega : x-(j-1) < C.n-(j-1)) (link rfl (by omega) (by omega))
    rw [push_at,Nat.add_sub_of_le l.le,push_right (by omega : 1 ≤ x-(j-1)),
      Nat.sub_add_cancel (by omega : j-1 ≤ x)] at d
    exact Table.trans y.bit d (minG d)
  exact f.not_gt ((wt_power c l d).trans_lt (epsilon_mul e lo hi))

theorem thin_fixed (u : Thin s) (q : Relative s) (e : ω ^ rank s = rank s) : Strong s := by
  have b := u.pre (by decide : 1 < 2) |>.mpr (base_peak 0).bit
  have k := bound b
  have v : rank s = wt 1 (code s) := (isNormal_opow one_lt_omega0).strictMono.injective
    (e.trans u.power)
  rw [v] at e
  have link : Linked (code s) 1 (code s).n := by
    intro j l y
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rcases active_or (code s) 1 j with z|⟨g,i,t,w⟩
      · apply False.elim
        apply forecast_cut u q e l (a:=0) _ (by decide) (by simp)
        refine ⟨u.link (by omega) y,?_⟩
        intro h i r
        have a : i < 1 := lt_of_not_ge fun m => z m r
        exact ⟨(u.cross a l.le r).1.le,fun _ => Nat.le_of_lt_succ a⟩
      rcases t.eq_or_lt with rfl|t
      · exact lower w (Loc.of_bit b) (minG w)
      exact Table.trans (ih i (lt w) t ((lt w).trans y)) w (minG w)
  have m : 2 < (code s).n := by
    by_contra! h
    have f : wt 1 (code s) = 1 := by
      rw [wt_blank (by omega : (code s).n = 1+1) le_rfl
        (fun a t => a.not_gt (lt t)),wt_empty (by rw [take_n];omega)]
      simp
    exact (above_one e).ne f.symm
  apply Domain.strong
  refine ⟨code_order _,m,u.attached,?_,q⟩
  intro j l y
  by_contra d
  apply forecast_cut u q e l (a:=1) _ le_rfl (fun _ => link)
  refine ⟨link l y,?_⟩
  intro g i r
  rcases lt_or_ge i 1 with t|t
  · exact ⟨(u.cross t l.le r).1.le,fun _ => t.le⟩
  obtain ⟨rfl,rfl⟩ := (low_peak (link l y) d t).mp r
  exact ⟨le_rfl,fun _ => le_rfl⟩
end R5Z.Letter
