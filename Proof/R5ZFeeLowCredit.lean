import R5ZFeeLowAmounts
/-! returnLow 按真正的两份同父实额选择转交。末低位可能借到较低价，但此时已无后费。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {M : Sheet α} {C : Cash α}
    {keep : Addr → Bool} {X : List ℕ}

theorem Band.low_bit (p : LastPaid A r m H) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (t : 0 < g.deg) : A (H.tip r 0) r (r+1) ∧ H.tip r 0 < g := by
  obtain ⟨e,w,_⟩ := low_paid l.paid.1 t
  rw [s.low_address p] at e w;exact ⟨e,w⟩

/-- 真早父存在时两份同父额相同。其余情形允许恰好在末低位少付。 -/
theorem low_compare (u : LowLink A r x H ground) (p : LastPaid A r m H) (t : 0 < H.deg)
    (s : Band A H r g) (l : LastPaid A (r+1) r g) (w : 0 < g.deg)
    (v : M.Siblings A) (z : keep ground = false) (k : keep (H.tip r 0) = true) :
    lowActual M A r x keep ≤ lowPrior M A r H keep ∧
    (Continued A x (H.tip r 0) → lowActual M A r x keep = lowPrior M A r H keep) := by
  obtain ⟨a,b⟩ := s.low_bit p l w
  rw [low_start M u k z p t a,prior_start M k a l.paid.1 b]
  split
  next j =>
    have q := Sheet.settle_le v x (H.tip r 0)
    rw [M.old_eq (show (H.tip r 0).q < r+1 from Nat.lt_succ_self _) (.inr u.direct.1)] at q
    refine ⟨(credit_strict _).monotone ?_,fun ⟨_,_,y,a⟩ => (y.not_ge (j.high a)).elim⟩
    exact consLe.mpr (q.eq_or_lt.elim (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  exact ⟨le_rfl,fun _ => rfl⟩

theorem low_follow (u : LowLink A r x H ground) (p : LastPaid A r m H) (t : 0 < H.deg)
    (s : Band A H r g) (l : LastPaid A (r+1) r g) (w : 0 < g.deg)
    (v : R.Siblings A) (z : keep ground = false) (k : keep (H.tip r 0) = true)
    (y : Trace (col A x) x (H ≤ ·) X) :
    R.paid A x (H ≤ ·) X = returnLow (lowPrior R.toSheet A r H keep)
      (lowActual R.toSheet A r x keep) (R.paid A x (H ≤ ·) X) ∧
    (X ≠ [] → lowActual R.toSheet A r x keep = lowPrior R.toSheet A r H keep) := by
  cases y with
  | nil => simp [returnLow,Receipts.paid]
  | cons a _ =>
    have cont : Continued A x (H.tip r 0) := ⟨_,_,(Addr.tip_lt H r 0).trans_le a.allow,a.bit⟩
    have eq := (low_compare u p t s l w v z k).2 cont
    exact ⟨by rw [returnLow,if_pos eq],fun _ => eq⟩

local notation "booked" => book A M C

theorem low_receive (u : LowLink A r x H ground) (p : LastPaid A r m H) (t : 0 < H.deg)
    (s : Band A H r g) (l : LastPaid A (r+1) r g) (w : 0 < g.deg)
    (v : M.Siblings A) (z : keep ground = false) (k : keep (H.tip r 0) = true)
    (y : link A r H = some x) (openP : ¬ M.plus (r+1)) (ret : Retained booked A) :
    lowActual M A r x keep ≤ lowPrior M A r H keep ∧
    ((booked).atRow r H).later = returnLow (lowPrior M A r H keep) (lowActual M A r x keep)
      (laterCharge booked A x (H.tip r 0 < ·)) := by
  obtain ⟨X,e⟩ := trace_exists (A.fits x) (H ≤ ·) x
  refine ⟨(low_compare u p t s l w v z k).1,?_⟩
  rw [u.over_fee p t,later_charge _ e,back_paid ret l w openP y e]
  exact (low_follow (R:=booked) u p t s l w v z k e).1
end
end R5Z.Fee
