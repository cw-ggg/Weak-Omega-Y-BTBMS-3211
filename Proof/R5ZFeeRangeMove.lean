import R5ZFeeOwnMove
/-! 对任意合法组底与公开门，闭端前账和严格高段都随星号移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {f : α → β} {read : β → List ℕ} {stop stop' : ℕ → ℕ}
    {M : Sheet α} {N : Sheet β} {C : Cash α} {D : Cash β} {R : Receipts α} {T : Receipts β}
local notation "μ" => push q d

theorem private_range (p : Pricing A B q d h R T f read) (k : q < x) (l : x ≤ q+d)
    (b : Addr) (v : H.Valid) :
    privateBill T B (x+d) (b.map (μ)) (H.map (μ)) = (privateBill R A x b H).map (shift q d f) := by
  have c := p.copy.point p.width p.width' k l
  have t := sheet_rates p.copy c l p.accept p.order (fun ⦃_ _ _ _ _⦄ => p.current c l)
  have u : Closed q d (rangeRows (b.map (μ)) (H.map (μ))) := by
    intro a i r y z
    obtain ⟨e,g⟩ := of_decide_eq_true z
    exact decide_eq_true ⟨e.trans_le r.cap,(shiftMono q d).monotone ((r.iff_le (pushMono q d) v).mp g)⟩
  have eq : rangeRows (b.map (μ)) (H.map (μ)) ∘ move q d = rangeRows b H := by
    funext a
    simp only [Function.comp_apply,rangeRows,move,(shiftMono q d).lt_iff_lt,(shiftMono q d).le_iff_le]
  rw [privateBill,privateBill,t.marked p.copy c l (p.aligned c l) p.localFee.rename.strict u,eq]

local notation "L" => book A M C
local notation "V" => book B N D

theorem no_more (R : Receipts α) (u : ¬ Continued A x H) : laterCharge R A x (H < ·) = [] := by
  have t : Trace (col A x) x (H < ·) [] := .nil fun ⦃_ _⦄ _ a b => u ⟨_,_,a,b⟩
  rw [later_charge _ t];rfl

theorem read_more (p : Pricing A B q d h L V f read) (a : Admissible A M C) (e : Admissible B N D)
    (k : q < x) (l : x ≤ q+d) (H : Addr) :
    laterCharge V B (x+d) (H.map (μ) < ·) = (laterCharge L A x (H < ·)).map (shift q d f) := by
  by_cases z : Continued A x H
  · have p' : Pricing A B q d h (book A M (emptyCash α)) (book B N (emptyCash β)) f read :=
      ⟨p.copy,p.width,p.width',p.localFee,p.accept,p.order,p.current⟩
    rw [(same_owed a (empty_ok _ _) _).later (fun ⦃_ _⦄ y v => y.trans_le v),
      (same_owed e (empty_ok _ _) _).later (fun ⦃_ _⦄ y v => y.trans_le v)]
    exact more_shift p' (book_inputs p' (empty_moves _ _ _ _ _) k l) (p.copy.point p.width p.width' k l) l z
  rw [no_more _ z,no_more _ (mt (continues p.copy.slide (Nat.lt_succ_of_le l) k H).mp z)];rfl

theorem private_move (p : Pricing A B q d h L V f read) (a : Admissible A M C) (e : Admissible B N D)
    (k : q < x) (l : x ≤ q+d) (u : q ≤ m) (p0 : 0 < q) (b : Addr) (z : H.Valid) (j : ℕ) :
    privatePay V B (x+d) (m+d) (j+d) (b.map (μ)) (H.map (μ)) =
    (privatePay L A x m j b H).map (shift q d f) := by
  have w := collect_copy (h:=H) (j:=j) p.copy p.width p.width' u k p0
  rw [privatePay,privatePay,private_range p k l b z,← map_credit (shift_strict _ _ p.localFee.rename.strict)]
  by_cases v : CollectLow A x m j H
  · have y := Table.bound v.2.1.bit
    rw [p.width] at y
    rw [if_pos v,if_pos (w.mpr v),read_more p a e (k.trans v.1.1.left) (Nat.lt_succ_iff.mp y)]
  rw [if_neg v,if_neg (mt w.mp v)];rfl
end
end R5Z.Fee
