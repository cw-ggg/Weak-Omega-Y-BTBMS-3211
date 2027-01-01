import R5ZFeeAtPrice
/-! 去两裸以前先检验单笔。裸费被同父后费吸收时，游标和实际累计仍同步。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {D : List (Token α)} {a c : α} {r i q : ℕ} {W Z : List α}

theorem scan_shifted (d : OY.Desc Z) (P : List α) (W : List α) (D : List (Token α)) :
    scan (credit Z W) (credit Z P) D = scan W P D := by
  induction D generalizing P with
  | nil => rfl
  | cons u D ih =>
    rw [scan,scan,credit_assoc d]
    simp only [(credit_strict Z).le_iff_le,ih]

theorem scan_one (p : ∀ t ∈ D, (ofLex t).1 ≤ i) (a : α) :
    scan (credit [a] W) [] (credit [tag i a] D) = scan W [] D := by
  have v := scan_shifted (Z:=[a]) (by simp [OY.Desc]) [] W D
  rw [credit_nil] at v
  rw [← v]
  cases D with
  | nil =>
    rw [credit_nil,scan,scan,nil_credit,if_pos]
    · rfl
    change [a] ≤ credit [a] W
    exact (credit_nil _).symm.le.trans ((credit_strict _).monotone (nilLe _))
  | cons t D =>
    rw [credit]
    split
    next k =>
      have u : a < cost t := ((Prod.Lex.lt_iff.mp k).resolve_left (p t List.mem_cons_self).not_gt).2
      rw [scan,scan,nil_credit,credit,if_pos u]
    rw [nil_credit,scan,nil_credit,if_pos]
    · rfl
    change [a] ≤ credit [a] W
    exact (credit_nil _).symm.le.trans ((credit_strict _).monotone (nilLe _))

theorem amount_one (p : ∀ t ∈ D, (ofLex t).1 ≤ i) (a : α) :
    amount (credit [tag i a] D) = credit [a] (amount D) := by
  rw [amount,walk_credit (by simp [OY.Desc]),nil_credit,forget_credit (a:=tag i a) p,
    amount,walk_credit (by simp [OY.Desc]),nil_credit];rfl

theorem earlier_one (p : q ≤ i) (D : List (Token α)) (a : α) :
    earlier q (credit [tag i a] D) = earlier q D := by
  cases D with
  | nil => simp [earlier,tag,p.not_gt]
  | cons t D =>
    rw [credit]
    split
    · rfl
    simp [earlier,tag,p.not_gt]

omit [LinearOrder α] in
theorem later_bound (p : ∀ t ∈ D, (ofLex t).1 ≤ i) : ∀ t ∈ later q D, (ofLex t).1 ≤ i :=
  fun t u => p t (List.mem_filter.mp u).1

theorem later_one (p : q ≤ i) (d : OY.Desc D) (a : α) :
    later q (credit [tag i a] D) = credit [tag i a] (later q D) := by
  cases D with
  | nil => simp [later,tag,p]
  | cons t D =>
    by_cases u : q ≤ (ofLex t).1
    · rw [credit]
      split
      next b => simp only [later,List.filter_cons,decide_eq_true_eq,if_pos u];rw [credit,if_pos b]
      next b =>
        simp only [later,List.filter_cons,decide_eq_true_eq,if_pos u,nil_credit,show (ofLex (tag i a)).1 = i from rfl,if_pos p]
        rw [credit,if_neg b];rfl
    have n := (lt_of_not_ge u).trans_le p
    have l : t < tag i a := Prod.Lex.lt_iff.mpr (.inl n)
    rw [credit,if_neg l.not_gt,nil_credit]
    have e : later q (t::D) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro s h
      have w : s ≤ t := (List.mem_cons.mp h).elim Eq.le (fun y => d.le y)
      have e : (ofLex s).1 ≤ (ofLex t).1 := (Prod.Lex.le_iff.mp w).elim le_of_lt (fun v => v.1.le)
      exact fun y => u ((of_decide_eq_true y).trans e)
    rw [e,credit_nil,later,List.filter_cons,show (ofLex (tag i a)).1 = i from rfl,if_pos (decide_eq_true p)]
    change tag i a :: later q (t::D) = _;rw [e]
end
end R5Z.Fee
