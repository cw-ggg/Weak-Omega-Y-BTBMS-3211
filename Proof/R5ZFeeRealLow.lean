import R5ZFeeBlockExact
/-! 低接首父额以完整收费列为输入，未达到本组低位时严格较小。 -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m : ℕ} {A : Table} {h g b H : Addr}
    {R : Receipts α} {M : Sheet α}

def aboveGate (b : Addr) (h : Addr) := decide (b < h)

def personal (R : Receipts α) (A : Table) (r x : ℕ) (b : Addr) :=
  firstBlock r (laterCharge R A x (b < ·))

theorem LowExit.parent (e : LowExit A r x H ground) (l : ground ≤ b) (u : b < h) (y : A h i x) :
    i ≤ r := by
  rcases (e.left y).lt_or_eq with v|rfl
  · exact Nat.lt_succ_iff.mp v
  exact ((l.trans_lt u).not_ge (e.first y)).elim

theorem LowLink.personal (u : LowLink A r x H ground) (p : LastPaid A r m H) (t : 0 < H.deg)
    (v : R.Siblings A) (k : R.ValidAt A x (b < ·)) (l : ground ≤ b) (high : b < H.tip r 0) :
    Fee.personal R A r x b = (lowActual R.toSheet A r x (aboveGate b),laterCharge R A x (H ≤ ·)) := by
  have e : LowExit A r x H ground := ⟨fun ⦃_ _⦄ a => u.direct.2 ⟨_,a⟩,u.lowest.high,u.atRoot.high⟩
  obtain ⟨X,w⟩ := trace_exists (A.fits x) (b < ·) x
  rw [Fee.personal,later_charge _ w,← u.over_fee p t]
  exact block_exact v k w (fun ⦃_ _⦄ t y => t.trans_le y) (fun ⦃_ _⦄ t y => e.parent l t y)
    (own_block _ _ _ _) u.atRoot rfl high

theorem LowExit.less (u : LowExit A r x H ground) (w : A ground (r+1) x)
    (n : ¬ A (H.tip r 0) r x) (a : A (H.tip r 0) r (r+1)) (y : A g r (r+1)) (d : H.tip r 0 < g)
    (v : R.Siblings A) (k : R.ValidAt A x (b < ·)) (l : ground ≤ b) (high : b < H.tip r 0) :
    (personal R A r x b).1 < lowPrior R.toSheet A r H (aboveGate b) := by
  obtain ⟨X,f⟩ := trace_exists (A.fits x) (b < ·) x
  have top := block_upper v k f (fun ⦃_ _⦄ t y => t.trans_le y)
    (fun ⦃_ _⦄ t y => u.parent l t y) (own_block A x r b)
  rw [personal,later_charge _ f,prior_start _ (decide_eq_true high) a y d]
  refine top.trans_lt (lt_of_le_of_lt ?_ (credit_pos _ _))
  let L := (block A r x).filter (aboveGate b)
  have old : ∀ h ∈ L, h ∈ lowerRows A r H (aboveGate b) := by
    intro h e
    obtain ⟨m,q⟩ := List.mem_filter.mp e
    have z := (block_mem.mp m).1
    have t := (u.second z).lt_of_ne fun eq => n (eq ▸ z)
    exact List.mem_filter.mpr ⟨row_bit.mpr ⟨(at_child a t.le).mpr (Table.lower a (Table.loc z) t.le),t⟩,q⟩
  have sub := asc_sub (show L.Pairwise (· < ·) from (block_sorted _ _ _).filter _)
    (show (lowerRows A r H (aboveGate b)).Pairwise (· < ·) from (front_sorted _ _ _).filter _) old
  have eq : L.map (chargedRow R.toSheet A x) = L.map (chargedRow R.toSheet A (r+1)) := by
    apply List.map_congr_left
    intro h e
    have t := (row_bit.mp (List.mem_filter.mp (old _ e)).1).1
    unfold chargedRow Sheet.nominal
    rw [R.toSheet.old_eq (Table.lt t) (.inr ⟨_,w⟩)]
  exact (congrArg reduce eq).trans_le (sub_pay (sub.map _))
end
end R5Z.Fee
