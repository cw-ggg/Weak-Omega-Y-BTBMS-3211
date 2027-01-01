import R5ZLetterCompare

/-! 数字 4 的实际付款。它切开的后缀可以删去此前整个高段和其余块。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t : Expr} {x j a i : ℕ} {h : Addr}

theorem four_low (u : Strong s) (w : len s = x+1) (m : s.val = s.val.take x ++ [4])
    (l : 1 < x) (p : (code s).Peak x h a) : ¬High p.down x := by
  intro v
  have h₀ := (u.pre (by decide : 1 < 2)).mpr (base_peak 0).bit
  have r := u.cross.active p le_rfl (one_link u.upper h₀ l p.bound)
  have b := u.cross.down p r
  have k := (p.down_same l).mpr h₀
  have q : Upper p.down := by
    intro i y z
    rw [p.down_n] at z
    rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|g
    · exact v
    obtain ⟨_,_,t,r,y'⟩ := u.upper y (g.trans p.bound)
    exact ⟨_,_,(p.down_same g).mpr t,r,y'⟩
  obtain ⟨t,n,e,f,g⟩ := R5Global.last_peak w p
  have z : len t = x+1 := by rw [←code_n,←e,p.down_n]
  rw [e] at b k q
  obtain ⟨i,v⟩ := high_last z l k b q
  have eq := congrArg List.getLast? (f.symm.trans v)
  have eq' := congrArg List.getLast? (g.symm.trans m)
  simp at eq eq';omega

theorem four_drop (u : Strong s) (w : len s = x+1) (m : s.val = s.val.take x ++ [4])
    (l : 1 < x) {g : Addr} (y : 1 < i) : ¬ (code s) g i x := by
  intro d
  obtain ⟨h,a,p⟩ := (split_last _ _).resolve_left (fun e => e d)
  apply four_low u w m l p
  rcases lt_or_ge 1 a with t|t
  · obtain ⟨_,_,b,c,q⟩ := u.upper t (p.left.trans p.bound)
    exact ⟨_,_,(p.left_iff (lt b)).mpr b,c,q⟩
  exact ⟨_,_,(p.far_iff (t.trans_lt y)).mpr d,y.le,.inl y⟩

theorem Strong.take (u : Strong s) (k : 2 < j) (w : j ≤ len s) : Strong (Dynamics.take s j) := by
  have f : len (Dynamics.take s j) = j := List.length_take.trans (min_eq_left w)
  refine ⟨⟨?_,?_⟩,by omega,?_⟩
  · obtain ⟨r,h⟩ := u.start
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le k.le
    change ∃ l, s.val.take (2+i) = _
    rw [h,show 2+i = i+1+1 by omega,List.take_succ_cons,List.take_succ_cons]
    exact ⟨_,rfl⟩
  · change 1 ∉ (s.val.take j).tail
    obtain ⟨r,h⟩ := u.start
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [h,List.take_succ_cons,List.tail_cons]
    rw [show 2 :: r = s.val.tail by rw [h];rfl]
    exact fun v => u.tail (List.mem_of_mem_take v)
  intro i y z
  change i < (s.val.take j).length at z
  change 4 ≤ (s.val.take j)[i]
  rw [List.getElem_take];exact u.high y _

theorem four_free (u : Strong s) (j : ℕ) (w : 2+j < len s) (m : s.val[2+j] = 4) :
    (code s).Free 2 j := by
  let t := Dynamics.take s (2+j+1)
  have l : len t = 2+j+1 := List.length_take.trans (min_eq_left w)
  have f : t.val = t.val.take (2+j) ++ [4] := by
    change s.val.take (2+j+1) = (s.val.take (2+j+1)).take _ ++ _
    rw [List.take_take,min_eq_left (Nat.le_succ _),List.take_succ_eq_append_getElem w,m]
  have z : ∀ {h i}, 2 ≤ i → ¬(code s) h i (2+j) := by
    intro h i b v
    apply four_drop (u.take (by omega) w) l f (by omega) b (g:=h)
    rw [code_take];exact take_bit.mpr ⟨Nat.lt_succ_self _,v⟩
  intro h i k y a b v
  rcases b.eq_or_lt with rfl|d
  · exact z y v
  obtain ⟨_,_,c,_,r,_⟩ := code_order s d a v (z y)
  exact z (y.trans c.le) r

theorem four_suffix (u : Strong s) (q : Relative s) (j : ℕ) (w : 2+j < len s)
    (m : s.val[2+j] = 4) : ∃ t : Expr, (code t).Ins (code s) 2 j ∧
      t.val = 1 :: 2 :: s.val.drop (2+j) ∧ Failure.Local (code t) 2 := by
  obtain ⟨B,p⟩ := (four_free u j w m).omit (by rw [code_n];exact w.le)
  obtain ⟨t,rfl⟩ := (p.ordered (code_order _)).represent
  have b : Dynamics.take t 2 = (OmegaY.PTO.root 0).val := code_injective (by
    rw [code_take];exact take_eq (p.same.symm.trans u.pre) p.size (base_size 0))
  have h : t.val.take 2 = [1,2] := congrArg Subtype.val b
  refine ⟨t,p,?_,ins_local p (code_order _) (fun ⦃_ _ _⦄ e => q (by omega))⟩
  exact (List.take_append_drop 2 t.val).symm.trans (by rw [h,←ins_digits p];rfl)
end R5Z.Letter
