import R5ZCantor
/-! The exponent and the residue of a non-leaf both decrease. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
open Form
variable {α : Type} {r : α → Ordinal.{0}} {a b e t : Form α}

theorem Normal.member (h : Normal r t) (m : a ∈ parts t) :
    Normal r a ∧ ω ^ val r a ≤ val r t := by
  induction h with
  | empty => exact (List.not_mem_nil m).elim
  | leaf f =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨.leaf f,f.le⟩
  | @add e t u _ _ _ _ it =>
    change a ∈ e :: parts t at m
    rcases List.mem_cons.mp m with eq|j
    · subst a;exact ⟨u,le_self_add⟩
    exact ⟨(it j).1,(it j).2.trans le_add_self⟩

theorem Normal.leading (h : Normal r (more e t)) :
    log ω (val r (more e t)) = val r e := by
  have lo : ω ^ val r e ≤ val r (more e t) := le_self_add
  have hi : val r (more e t) < ω ^ Order.succ (val r e) := by
    apply h.under
    cases h with
    | add _ _ b _ =>
      intro a j
      rcases List.mem_cons.mp j with eq|m
      · subst a;exact Order.lt_succ _
      exact (b _ m).trans_lt (Order.lt_succ _)
  have p := opow_log_le_self ω (h.positive (by simp)).ne'
  exact le_antisymm (Order.lt_succ_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (p.trans_lt hi)))
    (Order.lt_succ_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp
      (lo.trans_lt (lt_opow_succ_log_self one_lt_omega0 _))))

theorem left_absorbed {a b : Ordinal.{0}} (u : a + b = b) (n : ℕ) : a * n ≤ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_comm,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (add_le_add_right ih _).trans_eq u

theorem residue {o : Ordinal.{0}} (nz : o ≠ 0) : o - ω ^ log ω o < o := by
  have split := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω nz)
  apply lt_of_le_of_ne (le_add_self.trans_eq split)
  intro eq
  rw [eq] at split
  obtain ⟨b,l,n,z⟩ := (lt_omega0_opow (Order.succ_ne_bot _)).mp (lt_opow_succ_log_self one_lt_omega0 o)
  exact z.not_ge ((mul_le_mul_left (opow_le_opow_right omega0_pos (Order.lt_succ_iff.mp l)) _).trans
    (left_absorbed split n))

theorem Normal.smaller (h : Normal r (more e t)) :
    val r e < val r (more e t) ∧ val r t < val r (more e t) := by
  have l := h.leading
  have u := residue (h.positive (by simp)).ne'
  rw [l] at u
  have v : val r e < val r (more e t) := by
    apply lt_of_le_of_ne ((right_le_opow _ one_lt_omega0).trans le_self_add)
    intro eq
    have b : ω ^ val r e ≤ val r (more e t) := le_self_add
    rw [eq] at b
    exact (h.rise (by simp)).not_ge b
  have z : val r (more e t) - ω ^ val r e = val r t := by
    apply add_left_cancel (a := ω ^ val r e)
    rw [Ordinal.add_sub_cancel_of_le (show ω ^ val r e ≤ val r (more e t) from le_self_add)]
    rfl
  exact ⟨v,z.symm.trans_lt u⟩

theorem Normal.unique (i : ∀ x y, ω ^ r x = r x → r x = r y → x = y) (h : Normal r a) (g : Normal r b)
    (eq : val r a = val r b) : a = b := by
  induction h generalizing b with
  | empty =>
    by_contra z
    exact (g.positive (Ne.symm z)).ne eq
  | @leaf x f =>
    obtain ⟨y,rfl⟩ := g.fixed.mp (by rw [← eq];exact f)
    exact congrArg atom (i _ _ f eq)
  | @add e t h j k l x y =>
    have w := Normal.add h j k l
    cases g with
    | empty => exact ((w.positive (by simp)).ne' eq).elim
    | leaf f => exact ((w.rise (by simp)).ne' (by rw [eq];exact f)).elim
    | @add u v hu hv m n =>
      have e1 := w.leading.symm.trans ((congrArg (log ω) eq).trans (Normal.add hu hv m n).leading)
      rw [val_more,val_more,e1] at eq
      rw [x hu e1,y hv (add_left_cancel eq)]

/-- Only the fixed points up to the given rank need to have names. -/
theorem represent (o : Ordinal.{0})
    (names : ∀ x ≤ o, ω ^ x = x → ∃ y, r y = x) : ∃ t, Normal r t ∧ val r t = o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    by_cases nz : o = 0
    · exact ⟨zero,.empty,nz.symm⟩
    by_cases fixed : ω ^ o = o
    · obtain ⟨y,h⟩ := names _ le_rfl fixed
      exact ⟨atom y,.leaf (h.symm ▸ fixed),h⟩
    have p := opow_log_le_self ω nz
    have small : log ω o < o := by
      apply lt_of_le_of_ne ((right_le_opow _ one_lt_omega0).trans p)
      intro e
      rw [e] at p
      exact fixed (le_antisymm p (right_le_opow _ one_lt_omega0))
    obtain ⟨e,he,ve⟩ := ih _ small (fun x l => names x (l.trans small.le))
    obtain ⟨t,ht,vt⟩ := ih _ (residue nz) (fun x l => names x (l.trans (residue nz).le))
    refine ⟨put e t,he.fold ht ?_,?_⟩
    · intro u m
      have le := (ht.member m).2.trans_lt (vt.trans_lt (residue nz))
      rw [ve]
      exact Order.lt_succ_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp
        (le.trans (lt_opow_succ_log_self one_lt_omega0 o)))
    rw [he.put_val,ve,vt,Ordinal.add_sub_cancel_of_le p]

end R5Z.Cantor
