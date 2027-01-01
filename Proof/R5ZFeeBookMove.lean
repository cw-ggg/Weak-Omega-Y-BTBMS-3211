import R5ZFeeCloseMove
/-! 星号片中的 book 从后向前计算，既可读下一列也可越过除尽的真实私段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
    {M : Sheet α} {N : Sheet β} {C : Cash α} {D : Cash β}
local notation "μ" => push q d

theorem step_moved (p : Pricing A B q d h R T f read) (k : q < r) (l : r ≤ q+d)
    (a : LastPaid A r m H) (t : 0 < H.deg) (cash : CashMoves A q d R.plus f C D)
    (ih : ∀ x, r < x → x ≤ q+d → Inputs A B q d x h R T f read) :
    step D T B (r+d) (H.map (μ)) = data q d f (step C R A r H) := by
  have c := p.copy.point p.width p.width' k l
  have y := p.prior_eq c l
  rw [prior_at R a,prior_at T ((peak_iff c).mpr a),Addr.deg_map,if_neg t.ne',if_neg t.ne',
    credit_nil,credit_nil] at y
  by_cases child : A.BelowCol r (r+1)
  · have u := Table.bound child.choose_spec
    rw [p.width] at u
    have s := (slotMax child).choose_spec
    have s' := slot_copy p.copy.slide u k.le s
    rw [Nat.add_right_comm r 1 d] at s'
    have target : B.BelowCol (r+d) (r+d+1) := ⟨_,s'.bit⟩
    have w := (slotMax target).choose_spec
    have e := le_antisymm (s'.high w.bit) (w.high s'.bit)
    obtain ⟨eq,more⟩ := close_moved p k (Nat.lt_succ_iff.mp u) s H cash ih
    simp only [step,dif_pos child,dif_pos target,e,eq,more,data,y]
  have n : ¬ B.BelowCol (r+d) (r+d+1) := by
    intro w
    have u := Table.bound w.choose_spec
    rw [p.width'] at u
    have eq := below p.copy.slide (by omega : r+1 < q+d+1) (by omega) r
    rw [push_right k.le,Nat.add_right_comm r 1 d] at eq
    exact child (eq.mp w)
  simp only [step,dif_neg child,dif_neg n,data,y,List.map_nil]

local notation "leftBook" => book A M C
local notation "rightBook" => book B N D

theorem book_inputs (p : Pricing A B q d h leftBook rightBook f read)
    (cash : CashMoves A q d M.plus f C D) (k : q < x) (l : x ≤ q+d) :
    Inputs A B q d x h leftBook rightBook f read := by
  suffices ∀ n, q+d ≤ x+n → Inputs A B q d x h leftBook rightBook f read from this (q+d) (by omega)
  intro n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro a
    have c := p.copy.point p.width p.width' k l
    refine ⟨fun ⦃_ _ _ _ _⦄ => p.current c l,?_,?_,?_⟩
    · intro b y z _
      have v := (mem_rows.mp y).1
      exact p.localFee.old_price p.copy c l (Table.pos v) (Table.valid v) z
    · intro i H y z
      exact p.localFee.settle p.copy p.width p.width' c l (Table.pos y.paid.1) (Table.valid y.paid.1) z
    intro i H y z
    have name := p.localFee.names x
    rw [push_right k.le] at name
    refine ⟨name,?_⟩
    rw [compute,compute]
    exact step_moved p k l y z cash (fun _ u v => ih (n-1) (by omega) (k.trans u) v (by omega))
end
end R5Z.Fee
