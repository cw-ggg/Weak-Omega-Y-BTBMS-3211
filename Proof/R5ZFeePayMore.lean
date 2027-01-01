import R5ZFeeReach
/-! 原有行被晚父接走时，其实际旧价完整保留或被实费吸收。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {P X Y : List (Token α)} {U V : List α} {m q : ℕ}

theorem sub_pay (s : U.Sublist V) : reduce U ≤ reduce V := by
  induction s with
  | slnil => exact le_rfl
  | @cons _ _ a _ ih =>
    rw [reduce]
    exact ih.trans (suffix_le (credit_suffix _ _) (credit_desc (by simp [Desc]) (reduce_desc _)))
  | cons_cons a _ ih =>
    rw [reduce,reduce];exact (credit_strict [a]).monotone ih

theorem asc_sub (s : U.Pairwise (· < ·)) (t : V.Pairwise (· < ·)) (b : ∀ a ∈ U, a ∈ V) :
    U.Sublist V := by
  classical
  have e : U = V.filter (fun a => decide (a ∈ U)) := by
    apply s.eq_of_mem_iff (t.filter _)
    intro a
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun u => ⟨b _ u,u⟩,And.right⟩
  exact e.symm ▸ (List.filter_sublist (p:=fun a => decide (a ∈ U)) (l:=V))

theorem later_reduce (p : Desc (P.map fun a => (ofLex a).1)) (q : ℕ) :
    later q (reduce P) = reduce (later q P) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.map_cons] at p
    by_cases v : q ≤ (ofLex a).1
    · have f : later q (a::P) = a::later q P := by simp [later,v]
      rw [f,reduce,reduce,← ih p.tail]
      cases h : reduce P with
      | nil => simp [credit,later,v]
      | cons b V =>
        rw [credit]
        by_cases y : q ≤ (ofLex b).1
        · unfold later; by_cases e : a < b <;> simp [v,y,credit,e]
        have all : ∀ s ∈ b::V, (ofLex s).1 < q := by
          intro s t
          have d := reduce_desc P
          rw [h] at d
          have l : s ≤ b := (List.mem_cons.mp t).elim Eq.le (fun f => d.le f)
          exact ((Prod.Lex.le_iff.mp l).elim le_of_lt (fun z => z.1.le)).trans_lt (lt_of_not_ge y)
        have nil : later q (b::V) = [] := List.filter_eq_nil_iff.mpr
          (fun s e => by simp [(all _ e).not_ge])
        have ba : b < a := Prod.Lex.lt_iff.mpr (.inl ((lt_of_not_ge y).trans_le v))
        rw [if_neg ba.not_gt,nil,credit_nil]
        unfold later at *
        rw [List.filter_cons,if_pos (decide_eq_true v),nil_credit,nil]
    have f : ∀ s ∈ a::P, (ofLex s).1 < q := by
      intro s k
      have z : (ofLex s).1 ≤ (ofLex a).1 := (List.mem_cons.mp k).elim (fun e => by rw [e])
        (fun e => p.le (List.mem_map_of_mem e))
      exact z.trans_lt (lt_of_not_ge v)
    rw [later,later,List.filter_eq_nil_iff.mpr (fun s k => by simp [(f _ (reduced_mem k)).not_ge]),
      List.filter_eq_nil_iff.mpr (fun s k => by simp [(f _ k).not_ge])];rfl

theorem credit_pre (P X : List (Token α)) : preceding (credit P X) X <+: P := by
  induction P with
  | nil => simp [preceding]
  | cons a P ih =>
    cases X with
    | nil => simp [preceding]
    | cons x X =>
      rw [credit]
      split
      · simp [preceding]
      obtain ⟨T,r⟩ := ih
      have h := (credit_suffix P (x::X)).length_le
      rw [preceding,List.length_cons,Nat.succ_sub h,List.take_succ_cons]
      exact ⟨T,congrArg (a::·) r⟩

theorem prefix_amount (v : X <+: P) : amount X ≤ amount P := by
  obtain ⟨U,rfl⟩ := v
  rw [amount_append];exact walk_ge _ _

theorem early_enough (p : Desc (P.map (fun a => (ofLex a).1)))
    (r : Desc (Y.map (fun a => (ofLex a).1))) (u : (P.map cost).Sublist (Y.map cost)) :
    amount (preceding (credit (reduce P) X) X) ≤ amount (reduce Y) := by
  apply (prefix_amount (credit_pre _ _)).trans
  rw [forget_tags p,forget_tags r];exact sub_pay u

end
end R5Z.Fee
