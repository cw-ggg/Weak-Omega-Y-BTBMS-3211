import R5ZFeeOver
/-! 真正收足时的两列。原根在恰到最高行的情形也确已取得全额。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h b : Addr} {x q d j v m : ℕ}
    {M : Sheet α} {C : Cash α} {R : Receipts α}

theorem high_true (p : LastPaid A x m H) (z : 0 < H.deg)
    (e : R.owed x m H = [mark m (pureFee H.deg)]) :
    total R A x = ledger R.toSheet A x .sky := by
  rw [total_eq R p z,e,sky_pay _ p,chargedRow,Sheet.nominal,if_neg z.ne'];rfl

local notation "booked" => book A M C

theorem over_full (p : LastPaid A x m H) (z : 0 < H.deg) (s : M.Siblings A)
    (y : Admissible A M C) (l : H < h) (b : A h x (x+1)) :
    (booked).owed x m H = [mark m (pureFee H.deg)] := by
  have v := (step_read y (compute A M C x H)).register p z s
  exact Advance.due_full _ ((booked).pos _) v.valid (v.high l b) m

theorem late_full (f : First A q d j) (o : A.Ordered) (p : PeakLate A q (q+d) v b)
    (k : Taken A q b) (s : M.Siblings A) (y : Admissible A M C) :
    ∃ a, total booked A (q+d) = credit (ledger M A (q+d) b) [mark v a] ∧
      (0 < b.deg → a = pureFee b.deg) := by
  have p' := p.last (f.last o) k
  rcases Nat.eq_zero_or_pos b.deg with z|z
  · exact ⟨_,low_pay booked p' z,fun h => (h.ne' z).elim⟩
  obtain ⟨h,t,u⟩ := over_late f o p k
  refine ⟨pureFee b.deg,?_,fun _ => rfl⟩
  rw [total_eq booked p' z,over_full p' z s y u t];rfl
end
end R5Z.Fee

namespace R5Z.Fee.Pieces
open OY OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m v : ℕ} {H h b : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem root_full (f : First A q d j) (o : A.Ordered) (p : PeakLate A q (q+d) v b)
    (k : Taken A q b) (s : (sheet plus z).Siblings A) (y : Admissible A (sheet plus z) C)
    (w : Prices A plus z) (l : LastPaid A q m H) :
    total booked A q = ledger (sheet plus z) A q .sky := by
  have a := (cover_top f o p l).mp k
  rcases Nat.eq_zero_or_pos H.deg with t|t
  · exact low_true booked l t (Table.lt l.paid.1) (.inl rfl) (alive_both f o a).1
  apply high_true (R:=booked) l t
  have width := f.over.width
  rcases (show 1 ≤ d from width).eq_or_lt with rfl|long
  · have step := Nat.lt_succ_iff.mp (Table.lt p.paid.1)
    have e : v = q := le_antisymm step p.late
    subst v
    rcases (k l.paid.1).lt_or_eq with lt|eq
    · exact over_full l t s y lt p.paid.1
    subst b
    have r := p.last (f.last o) k
    have top : Band A H q H := .top ⟨a,fun ⦃_⦄ y => r.high y⟩
    have miss : ¬ Unfilled booked q ((booked).name q) := by
      intro small
      have u := w.quiet l top t r small
      obtain ⟨g,h,z1⟩ := over_late f o p k
      exact z1.not_ge ((u.bottom h).trans (ground_le (Table.valid l.paid.1)))
    have reg := (step_read y (compute A (sheet plus z) C q H)).register l t s
    rw [← fixed_read reg];exact reg.close l top r ((booked).pos _) le_rfl (.inr miss)
  obtain ⟨g,h,u⟩ := fast_step f o long p
  exact over_full l t s y ((k l.paid.1).trans_lt u) h
end
end R5Z.Fee.Pieces
