import R5ZFeeFilled
/-! 首败时旧根与落点的完整游标等式，含没有旧行、末低位、旧根已收满三种边界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h b : Addr} {x q d j v m : ℕ}
    {M : Sheet α} {C : Cash α} {R : Receipts α}

theorem no_rows (R : Receipts α) (y : ¬ ∃ i g, A g i q) : total R A q = ledger R.toSheet A q .sky := by
  have e : rows A q = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ t => y ⟨_,_,(mem_rows.mp t).1⟩)
  rw [total,← rows_parents,ledger,sky_eq,e];rfl

theorem exact_less (p : LastPaid A q m H) (t : 0 < H.deg) (s : ExactExit R A q d m H) :
    face R A q (q+d) < amount (total R A q) := by
  obtain ⟨a,T,e,z⟩ := s.strict
  rw [total_eq R p t,e]
  obtain ⟨Z,K,j,c,y⟩ := retained (reduce_desc _) (front_parent R.toSheet p) T a
  have d0 : Desc (amount Z) := by rw [amount,walk_credit (by simp [Desc]),nil_credit];exact reduce_desc _
  rw [← front_amount,j,amount_append,absorb d0 y] at z
  change _ < amount (credit (reduce (frontSlots R.toSheet A q H)) (tag m a::T))
  rw [c,amount_append];exact z.trans_le (walk_ge _ _)

def DueOld (A : Table) (q x : ℕ) := ∃ m H, LastPaid A q m H ∧ ¬ A H q x

structure PhysicalExit (R : Receipts α) (A : Table) (q d : ℕ) : Prop where
  query : tailAt R A q (q+d) = scan (face R A q (q+d)) [] (total R A q)
  needs : DueOld A q (q+d) ↔ face R A q (q+d) < amount (total R A q)
  closed : ¬ DueOld A q (q+d) → tailAt R A q (q+d) = []
  high : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → ¬ A H q (q+d) → ExactExit R A q d m H

end
end R5Z.Fee

namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m v : ℕ} {H h b : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem ordinary_filled (f : First A q d j) (o : A.Ordered) (a : A h q (q+d))
    (w : Prices A plus z) (y : Admissible A (sheet plus z) C) (n : ¬ DueOld A q (q+d)) :
    tailAt booked A q (q+d) = [] ∧ amount (total booked A q) ≤ face booked A q (q+d) := by
  obtain ⟨v,b,p⟩ := late_exists a
  have s := twin_siblings o (accepts w.names) (w.twins o)
  by_cases yes : ∃ i g, A g i q
  · obtain ⟨_,_,bit⟩ := yes
    obtain ⟨m,H,l,_⟩ := lastPaid bit
    have c : Taken A q b := (cover_top f o p l).mpr (by by_contra u;exact n ⟨_,_,l,u⟩)
    exact filled f o a p c s y (root_full f o p c s y w l)
  exact filled f o a p (fun ⦃_ _⦄ b => (yes ⟨_,_,b⟩).elim) s y (no_rows booked yes)

/-- 整根出口。只对确需旧父的情形查 B。 -/
theorem Ordinary.completeExit (k : Ordinary A q d j plus z C) (f : First A q d j) (o : A.Ordered)
    (a : A h q (q+d)) (pay : DueOld A q (q+d) → Route booked A q (q+d)) :
    PhysicalExit booked A q d := by
  by_cases old : DueOld A q (q+d)
  · have route := pay old
    have hi := fun ⦃m H⦄ (p : LastPaid A q m H) t n => k.localExit f o a p t n route
    have s := k.sources o
    obtain ⟨m,H,p,n⟩ := old
    have e : face booked A q (q+d) < amount (total booked A q) ∧
        tailAt booked A q (q+d) = scan (face booked A q (q+d)) [] (total booked A q) := by
      rcases Nat.eq_zero_or_pos H.deg with l|l
      · exact low_exit f o a p l n route s.kept ((s.inspected o).accounts o).siblings s.cap
      exact ⟨exact_less p l (hi p l n),(hi p l n).query⟩
    have due : DueOld A q (q+d) := ⟨_,_,p,n⟩
    exact ⟨e.2,iff_of_true due e.1,fun y => (y due).elim,hi⟩
  obtain ⟨u,t⟩ := ordinary_filled f o a k.prices k.cap old
  exact ⟨u.trans (scan_done t).symm,iff_of_false old t.not_gt,fun _ => u,
    fun ⦃_ _⦄ p _ n => (old ⟨_,_,p,n⟩).elim⟩
end
end R5Z.Fee.Pieces
