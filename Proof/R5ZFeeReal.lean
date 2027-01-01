import R5ZFeeCells
/-! 普通末高首差。入口只需原表、原始饱和清单与各副列的单片核验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {A B : Table} {q r d j x i m : ℕ} {H h g : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν]
  {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}

local notation "R" => book A (sheet plus z) C

structure Inspected (A : Table) (q d j : ℕ) (plus : ℕ → Prop)
    (z : ℕ → Material γ β ν) (C : Cash (Packet γ β ν)) : Prop where
  names : FitsName A plus z
  siblings : Twins (sheet plus z) A
  paid : Admissible A (sheet plus z) C
  retained : Retained (book A (sheet plus z) C) A
  sorted : ∀ i, Legal (z i)
  recognize : ∀ ⦃r m H g⦄, Couple (book A (sheet plus z) C) A q d j r m H g →
    Identification A r H plus (z (r+1)) ∧ Identification A (r+d) H plus (z (r+d+1))
  localFees : ∀ ⦃r m H g⦄, Couple (book A (sheet plus z) C) A q d j r m H g →
    Quiet A q r ground (initial H r) → Quiet A (q+d) (r+d) ground (initial H (r+d)) →
    Matched ((sections A r H).map (moveWord q d)) (sections A (r+d) H)
      (cells (z (r+1))) (cells (z (r+d+1)))

theorem Inspected.accounts (i : Inspected A q d j plus z C) (o : A.Ordered) : Accounts R A q d j :=
  computed o (accepts i.names) i.siblings i.paid (fun _ => bill_pos _) _ _ _

theorem Inspected.rule (i : Inspected A q d j plus z C) (f : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) : PrivateRule R A q d j := by
  intro r m H g p ih
  obtain ⟨B,w⟩ := f.forecast
  obtain ⟨a,t⟩ := i.recognize p
  have v := unfilled_left w p a t
  have l := (a.read p.entry.fromQ).mp v
  have u := (t.read (Nat.add_le_add_right p.entry.fromQ d)).mp p.openR
  have y := i.localFees p l u
  refine ⟨v,?_⟩
  rcases y.prices (i.sorted _) (section_order f o p.entry p.next p.pos l u) with e|⟨e,m⟩
  · exact .inl e
  have c := reopen f o i.retained p v.1 l u m w
  exact .inr ⟨e,c.forward w (i.accounts o) f o b p.entry p.next ih⟩

/-- (10.6) 在由 `book` 计算的普通末高结余上。私价按每一份的低片实件验证。 -/
theorem Inspected.first (i : Inspected A q d j plus z C) (f : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (a : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d)) :
    (R).owed q m H ≤ (R).owed (q+d) m H :=
  (i.accounts o).first f o b (i.rule f o b) a t n
end
end R5Z.Fee.Pieces
