import R5ZFeeWhole
/-! 旧根已被覆盖时的实际早字和原根实付查询均为空。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h b : Addr} {x q d j v m : ℕ}
    {M : Sheet α} {C : Cash α} {R : Receipts α}

theorem amount_grows (M : Sheet α) (p : LastPaid A x m H) (a : Letter α) :
    amount (ledger M A x H) < amount (credit (ledger M A x H) [mark m a]) := by
  obtain ⟨Z,K,e,c,y⟩ := retained (reduce_desc _) (front_parent M p) [] a
  have d0 : Desc (amount Z) := by rw [amount,walk_credit (by simp [Desc]),nil_credit];exact reduce_desc _
  change _ < amount (credit (reduce (frontSlots M A x H)) [tag m a])
  have eq : amount (Z ++ [tag m a]) = credit (amount (ledger M A x H)) [a] := by
    rw [ledger,e,amount_append,amount_append,absorb d0 y];rfl
  rw [c,eq];exact credit_pos _ _

theorem amount_old (M : Sheet α) (p : LastPaid A x v b) (t : q ≤ v)
    (r : A.Return q x) (c : Inside A q x) (H : Addr) :
    amount (ledger M A q H) ≤ amount (ledger M A x H) := by
  have low := early_paid_for r c M H
  have all : ∀ a ∈ ledger M A x H, q ≤ (ofLex a).1 := by
    intro a y
    obtain ⟨j,u,f⟩ := List.mem_map.mp (reduced_mem y)
    subst a
    have z := (at_front.mp u).1
    exact t.trans (payer_antitone (A.fits _) z p.paid (p.high z.1))
  have ee : earlier q (ledger M A x H) = [] := List.filter_eq_nil_iff.mpr (fun a y => by simp [(all _ y).not_gt])
  have eg : later q (ledger M A x H) = ledger M A x H := List.filter_eq_self.mpr
    (fun a y => decide_eq_true (all _ y))
  rw [ee,eg] at low;simpa [preceding] using low

theorem exact_cover (p : LastPaid A x v b) (t : q ≤ v) (a : Letter α)
    (e : total R A x = credit (ledger M A x b) [mark v a]) :
    tailAt R A q x = [] ∧ face R A q x = amount (total R A x) := by
  have u : ∀ s ∈ total R A x, q ≤ (ofLex s).1 := by
    rw [e]
    intro s y
    rcases credit_mem y with h|h
    · exact t.trans (front_parent M p _ h)
    obtain rfl := List.mem_singleton.mp h;exact t
  have k : later q (total R A x) = total R A x := List.filter_eq_self.mpr
    (fun a y => decide_eq_true (u a y))
  exact ⟨List.filter_eq_nil_iff.mpr (fun a y => by simp [(u a y).not_gt]),congrArg _ k⟩

local notation "booked" => book A M C

theorem filled (f : First A q d j) (o : A.Ordered) (a : A h q (q+d))
    (p : PeakLate A q (q+d) v b) (k : Taken A q b) (s : M.Siblings A) (y : Admissible A M C)
    (e : total booked A q = ledger M A q .sky) :
    tailAt booked A q (q+d) = [] ∧ amount (total booked A q) ≤ face booked A q (q+d) := by
  have z := p.last (f.last o) k
  obtain ⟨u,r,t⟩ := late_full f o p k s y
  obtain ⟨empty,fee⟩ := exact_cover z p.late u r
  refine ⟨empty,?_⟩
  have v0 := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,a⟩
  rw [e,fee]
  by_cases h0 : ∃ i, A b i q
  · obtain ⟨_,w⟩ := h0
    have full : total booked A (q+d) = ledger M A (q+d) .sky := by
      rcases Nat.eq_zero_or_pos b.deg with l|l
      · have old := Table.lt (Table.root w)
        rw [low_pay booked z l,sky_pay _ z,chargedRow,Sheet.nominal,if_pos l,
          Sheet.settle_live _ old stay (alive_both f o a).2,Sheet.old_eq _ old stay];rfl
      rw [r,t l,sky_pay _ z,chargedRow,Sheet.nominal,if_neg l.ne']
    rw [full];exact amount_old M z p.late v0 stay _
  have all : front A q b = rows A q := List.filter_eq_self.mpr fun i y => by
    have u := (mem_rows.mp y).1
    exact decide_eq_true ((k u).lt_of_ne (fun t => h0 ⟨_,t ▸ u⟩))
  have eq : ledger M A q .sky = ledger M A q b := by rw [ledger,ledger,sky_eq,frontSlots,all];rfl
  rw [eq,r];exact (amount_old M z p.late v0 stay b).trans (amount_grows M z u).le

end
end R5Z.Fee
