import R5ZFeePublishedBlock
/-! §7.3 式 (4) 的两份同父额都直接切自公开列。后一列在私段以后，即使提前退出也不重新发出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open Classical OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}

def proposed (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (b : Addr) (r : ℕ) :=
  let j := stop (r+1)
  if A.BelowCol (r+1) j then firstBlock r (published R A stop b j) else ([],[])

theorem proposed_eq (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (st : stop (r+1) = Fee.post A r H) (b : Addr) :
    proposed R A stop b r = offered R A r H b := by
  rw [proposed,st,offered]
  split
  next v =>
    obtain ⟨_,seg⟩ := sections_spec p t a
    obtain ⟨u,y⟩ := v
    have c := seg.out (Table.bound y)
    have e := le_antisymm ((sep_front c y).2 rfl) (ground_le (Table.valid y))
    subst u
    have w := sep_low p t c y
    have k : Direct A (r+1) (post A r H) := ⟨⟨_,y⟩,fun ⦃_⦄ h => w.left h.choose_spec⟩
    rw [published,low_plain k ⟨y,w.first⟩];rfl
  rfl

local notation "booked" => book A M C

def LowPayment (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (b : Addr) (r : ℕ) (H : Addr) :=
  let P := firstBlock r (published R A stop b (r+1))
  let Q := proposed R A stop b r
  P.1 = lowPrior R.toSheet A r H (aboveGate b) ∧ Q.1 ≤ P.1 ∧
    P.2 = (R.atRow r H).later ∧ P.2 = returnLow P.1 Q.1 Q.2

theorem low_payment (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (v : M.Siblings A) (cap : Admissible A M C) (st : stop (r+1) = Fee.post A r H)
    (z : ground ≤ b) (high : b < H.tip r 0) : LowPayment booked A stop b r H := by
  rw [LowPayment,published_block o p t a s l w n ret v cap st b,proposed_eq p t a st b]
  obtain ⟨q,e⟩ := actual_post o p t a s l w n ret v cap z high
  exact ⟨rfl,q,rfl,e⟩

namespace Pieces
variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {D : Cash (Packet γ β ν)}
local notation "realBook" => book A (sheet plus z) D

theorem Ordinary.payment (k : Ordinary A q d j plus z D) (o : A.Ordered)
    (p : LastPaid A r m H) (t : 0 < H.deg) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (u : Unfilled realBook r ((realBook).name r))
    (st : stop (r+1) = Fee.post A r H) (base : ground ≤ b) (high : b < H.tip r 0) :
    LowPayment realBook A stop b r H :=
  low_payment o p t (k.prices.quiet p s w l u) s l w u.1 (k.sources o).kept
    (((k.sources o).inspected o).accounts o).siblings k.cap st base high
end Pieces
end
end R5Z.Fee
