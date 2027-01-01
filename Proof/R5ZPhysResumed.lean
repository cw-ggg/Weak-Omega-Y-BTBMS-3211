import R5ZPhysFill

/-! 匹配的未读列在查询额之后产生完全相同的累计、未满标记和最低回复。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {w d z x p i j k : ℕ} {c a : Column} {R T : Row Key} {Q : List Key}

theorem resumed_due (n : Noninc Q) (h : i < (rest R Q).length) :
    due R (pos R Q+i) = nu (Q ++ (keys (rest R Q)).take (i+1)) := by
  have l : pos R Q + (i+1) ≤ (keys R).length := by
    rw [rest,List.length_drop] at h
    rw [keys_length];omega
  have a := cursor_spec (keys R) Q n
  have lt : pos R Q < (keys R).length := by omega
  rw [due,Nat.add_assoc,rest,keys_drop]
  exact (reset_nu _ Q lt n a.1 (a.2 lt) (by omega) l).symm

theorem resumed_unpaid (n : Noninc Q) (e : rest R Q = rest T Q) (i : ℕ) :
    unpaid R (pos R Q+i) = unpaid T (pos T Q+i) := by
  have get : R[pos R Q+i]? = T[pos T Q+i]? := by
    rw [← List.getElem?_drop,← List.getElem?_drop (xs := T)];exact congrArg (·[i]?) e
  rw [unpaid,unpaid,get]
  cases h : T[pos T Q+i]? with
  | none => rfl
  | some b =>
    have y : i < (rest T Q).length := by
      rw [rest,List.length_drop];have := (List.getElem?_eq_some_iff.mp h).1;omega
    have l : i < (rest R Q).length := e.symm ▸ y
    have eq := (resumed_due n l).trans ((congrArg (fun U => nu (Q ++ (keys U).take (i+1))) e).trans (resumed_due n y).symm)
    simp only [due] at eq
    simp only [eq]

def Cleared (R : Row Key) (Q : List Key) : Prop :=
  ∀ i, mark R = some i → Q < due R i

theorem Cleared.after (a : Cleared R Q) (n : Noninc Q) (m : mark R = some i) : pos R Q ≤ i := by
  by_contra! v
  exact (a i m).not_ge ((cutQuery_mono (keys R) v).trans (cursor_spec _ _ n).1)

theorem mark_of_unpaid (u : unpaid R i = true) : ∃ j, mark R = some j := by
  have l : i < R.length := by
    by_contra! h;rw [unpaid,List.getElem?_eq_none h] at u;contradiction
  cases e : mark R with
  | none => exact ((List.find?_eq_none.mp e _ (List.mem_range.mpr l)) u).elim
  | some j => exact ⟨_,rfl⟩

theorem mark_resumes (n : Noninc Q) (e : rest R Q = rest T Q) (a : Cleared R Q)
    (m : mark R = some i) : ∃ j, mark T = some j ∧ j ≤ pos T Q+(i-pos R Q) := by
  have u := (mark_spec m).2
  have v := resumed_unpaid n e (i-pos R Q)
  rw [Nat.add_sub_of_le (a.after n m),u] at v
  obtain ⟨j,l⟩ := mark_of_unpaid v.symm
  exact ⟨j,l,first_mark l v.symm⟩

theorem resumed_match (n : Noninc Q) (e : rest R Q = rest T Q) (a : Cleared R Q) (b : Cleared T Q)
    (m : mark R = some i) : ∃ j, mark T = some j ∧ due T j = due R i ∧
      rest T (due T j) = rest R (due R i) := by
  obtain ⟨j,g,k⟩ := mark_resumes n e a m
  obtain ⟨i',f,v⟩ := mark_resumes n e.symm b g
  obtain rfl := Option.some.inj (f.symm.trans m)
  have u := a.after n m
  have y := b.after n g
  have l : i' - pos R Q < (rest R Q).length := by
    rw [rest,List.length_drop];have := (mark_spec m).1;omega
  have h : i' - pos R Q < (rest T Q).length := by rw [← e];exact l
  have s := resumed_due n l
  have t := resumed_due n h
  rw [Nat.add_sub_of_le u,e] at s
  rw [show pos T Q+(i'-pos R Q) = j by omega,← s] at t
  refine ⟨j,g,t,?_⟩
  rw [t];exact rest_match _ _ n (cutQuery_noninc _ _) (a _ m).le e.symm

/-- 二列在 Q 的真实未读串一致，两者都没有早于或等于 Q 的未满标记。 -/
theorem same_minimum (h : x ≤ z) (well : Earlier x a) (n : Noninc Q)
    (e : rest (priceRow x a) Q = rest (priceRow z c) Q)
    (a0 : Cleared (priceRow x a) Q) (b0 : Cleared (priceRow z c) Q) :
    forest (closeLevel z c) = shift x (z-x) (forest (closeLevel x a)) := by
  rw [shift_cols]
  apply congrArg forest
  apply close_from_next _ le_rfl (Nat.add_sub_of_le h).symm
  cases m : mark (priceRow x a) with
  | none =>
    have y : mark (priceRow z c) = none := by
      cases g : mark (priceRow z c) with
      | none => rfl
      | some j =>
        obtain ⟨_,u,_⟩ := mark_resumes n e.symm b0 g
        rw [m] at u;contradiction
    simp [nextMin,y,m]
  | some i =>
    obtain ⟨j,g,eq,f⟩ := resumed_match n e a0 b0 m
    have past : moved x (z-x) (priceRow x a) = priceRow x a := moved_old _ le_rfl well
    apply moved_next_at _ le_rfl (Nat.add_sub_of_le h).symm m g
    · rw [← moved_due,past,eq]
    rw [← moved_rest,← moved_due,past,f]

theorem same_minimum_le {H : Forest} (h : x ≤ z) (well : Earlier x a) (n : Noninc Q)
    (e : rest (priceRow x a) Q = rest (priceRow z c) Q)
    (a0 : Cleared (priceRow x a) Q) (b0 : Cleared (priceRow z c) Q)
    (closed : forest (closeLevel x a) ≤ H) :
    forest (closeLevel z c) ≤ shift x (z-x) H :=
  (same_minimum h well n e a0 b0).trans_le (shift_le_shift_D3 _ _ closed)

end R5Z.Phys
