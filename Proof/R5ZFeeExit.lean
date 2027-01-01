import R5ZFeeCover
/-! (10.7) 直接在首败原表上查目标已经给到晚父的实际累计。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h : Addr} {q d j m : ℕ}
  {M : Sheet α} {C : Cash α}


/-- 同时读带父实串、实际累计及按金额查询的旧余字，完整保留原表右文。 -/
structure ExactExit (R : Receipts α) (A : Table) (q d m : ℕ) (H : Addr) : Prop where
  strict : ∃ a T, R.owed q m H = mark m a::T ∧
    face R A q (q+d) < credit (reduce (before R.toSheet A q H)) [a]
  same : R.owed q m H = R.owed (q+d) m H
  query : tailAt R A q (q+d) = scan (face R A q (q+d)) [] (total R A q)

local notation "booked" => book A M C
theorem exact_exit (f : First A q d j) (o : A.Ordered) (b : A h q (q+d))
    (p : LastPaid A q m H) (z : 0 < H.deg) (n : ¬ A H q (q+d))
    (c : Accounts booked A q d j) (k : Retained booked A) (w : PrivateRule booked A q d j)
    (y : Routed booked A q (q+d)) : ExactExit booked A q d m H := by
  have t := f.entry o p n
  obtain ⟨l,u⟩ := c.rows t z
  have left := owed_desc k p z
  have right := owed_desc k t.right z
  have dir := c.first f o b w p z n
  obtain ⟨a,T,e⟩ := Advance.due_ne _ ((booked).pos _) l.valid m
  change (booked).owed q m H = tag m a::T at e
  rw [e] at left dir
  obtain ⟨v,s⟩ := physical_split (R:=booked) t.right z t.old right u.valid
  have o' := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,b⟩
  have budget := early_paid_for o' stay M H
  have bound := y.bound
  rw [s,total_eq _ p z,e] at bound
  have paid : amount (preceding (ledger M A q H) (earlier q (ledger M A (q+d) H))) ≤
      face booked A q (q+d) := budget.trans_eq v.symm
  have desc : Desc (earlier q (ledger M A (q+d) H)) := (reduce_desc _).filter _
  obtain ⟨lt,eq,cut⟩ := reach (reduce_desc _) (front_parent M p) left dir (credit_desc desc right)
    (ledger_suffix M o' stay H) paid bound
  rw [front_amount] at lt
  refine ⟨⟨a,T,e,lt⟩,e.trans eq,?_⟩
  rw [s,total_eq _ p z,e];exact cut.symm
end
end R5Z.Fee
