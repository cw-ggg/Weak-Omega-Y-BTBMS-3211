import R5ZFeeAllRows
/-! 最高行为低位且仍由早父支付时，末位没有退出，两个旧出口相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h b : Addr} {x q d j v m : ℕ}
    {M : Sheet α} {C : Cash α} {R : Receipts α}

theorem alive_both (f : First A q d j) (o : A.Ordered) (b : A h q (q+d)) :
    Inside A q (q+1) ∧ Inside A q (q+d+1) := by
  rw [Nat.add_right_comm q d 1]
  exact lives f o b (Nat.lt_succ_self _) f.over.start

theorem low_pair (R : Receipts α) (f : First A q d j) (o : A.Ordered) (b : A h q (q+d))
    (p : LastPaid A q m H) (z : H.deg = 0) (n : ¬ A H q (q+d)) :
    let a := mark m (R.old A q H)
    total R A q = credit (ledger R.toSheet A q H) [a] ∧
    total R A (q+d) = credit (ledger R.toSheet A (q+d) H) [a] := by
  obtain ⟨k,l⟩ := alive_both f o b
  have e := f.entry o p n
  have v := (Table.le p.paid.1).trans_lt e.old
  dsimp only
  rw [low_pay R p z,low_pay R e.right z,Sheet.settle_live _ v (.inl rfl) k,
    Sheet.settle_live _ v (.inr ⟨_,b⟩) l];exact ⟨rfl,rfl⟩

local notation "booked" => book A M C

theorem low_exit (f : First A q d j) (o : A.Ordered) (b : A h q (q+d))
    (p : LastPaid A q m H) (z : H.deg = 0) (n : ¬ A H q (q+d))
    (s : Route booked A q (q+d)) (k : Retained booked A) (w : M.Siblings A) (y : Admissible A M C) :
    face booked A q (q+d) < amount (total booked A q) ∧
    tailAt booked A q (q+d) = scan (face booked A q (q+d)) [] (total booked A q) := by
  have t := f.entry o p n
  obtain ⟨l,r⟩ := low_pair booked f o b p z n
  let a := M.old A q H
  have early : ∀ u ∈ [tag m a], (ofLex u).1 < q := by
    intro u h;obtain rfl := List.mem_singleton.mp h;exact t.old
  have face0 : face booked A q (q+d) = amount (later q (ledger M A (q+d) H)) := by
    rw [face,r];exact congrArg _ (later_credit (reduce_desc _) early)
  have tail0 : tailAt booked A q (q+d) = credit (earlier q (ledger M A (q+d) H)) [tag m a] := by
    rw [tailAt,r];exact earlier_credit (reduce_desc _) early
  have ret := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,b⟩
  have budget := (early_paid_for ret stay M H).trans_eq face0.symm
  have bound := s.reply o (f.last o) t.right t.old k w y
  rw [tail0,l] at bound
  have desc : Desc (earlier q (ledger M A (q+d) H)) := (reduce_desc _).filter _
  have one : Desc [tag m a] := by simp [Desc]
  obtain ⟨lt,_,cut⟩ := reach (reduce_desc _) (front_parent M p) one le_rfl (credit_desc desc one)
    (ledger_suffix M ret stay H) budget bound
  rw [tail0,l]
  refine ⟨?_,cut.symm⟩
  change _ < amount (credit (ledger M A q H) [tag m a])
  obtain ⟨Z,K,e,c,f0⟩ := retained (reduce_desc _) (front_parent M p) [] a
  have d0 : Desc (amount Z) := by rw [amount,walk_credit (by simp [Desc]),nil_credit];exact reduce_desc _
  rw [e,amount_append,absorb d0 f0] at lt
  rw [ledger,c,amount_append];exact lt
end
end R5Z.Fee
