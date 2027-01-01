import R5ZFeeResponse
/-! 首败的 (10.7) 只读取最高晚位的物理换父记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {b g H : Addr}
    {x q v m i d j : ℕ} {M : Sheet α} {R : Receipts α} {C : Cash α}

/-- B 在真实晚父 v 自己的指定地址 b 之后查下一付款父，不要求原根已经在路径中。 -/
def AtLast (R : Receipts α) (A : Table) (q x : ℕ) :=
  ∃ v b i active, PeakLate A q x v b ∧ Next (col A x) b i ∧
    let G := query (total R A) active (face R A q x)
    Coupled A b G ∧ G.bound v i (laterCharge R A x (b < ·))

theorem last_paid {V : Column} {fee : ℕ → Addr → OY.Projection.Letter α} {act : ℕ → Prop}
    (p : PeakLate A q x v b) (n : Next (col A x) b i)
    (c : PaidTurn A v b i V (query (total R A) act (face R A q x)) fee (laterCharge R A x (b < ·))) :
    AtLast R A q x := by
  obtain ⟨_,_,_,k⟩ := c.payment
  exact ⟨_,_,_,_,p,n,c.localStep,k⟩

theorem last_window {fee : ℕ → Addr → OY.Projection.Letter α} {act : ℕ → Prop}
    (p : PeakLate A q x v b) (n : Next (col A x) b i)
    (w : Physical.Window A b (total R A) act (face R A q x) fee)
    (small : Bypass (total R A) act (face R A q x))
    (c : (query (total R A) act (face R A q x)).bound v i (laterCharge R A x (b < ·))) :
    AtLast R A q x := ⟨_,_,_,_,p,n,w.coupled small,c⟩

local notation "booked" => book A M C

theorem AtLast.read (c : AtLast booked A q x) (k : LastPaid A x m H) (z : 0 < H.deg) (w : m < q)
    (d : Retained booked A) (s : M.Siblings A) (y : Admissible A M C) : FromLast booked A q x := by
  obtain ⟨v,b,i,a,p,f,r,t⟩ := c
  obtain ⟨V,h⟩ := terminal p k z w (owed_desc d k z) ((step_read y (compute A M C _ _)).valid k z s)
  obtain ⟨e,j,n,u⟩ := after_late p k w d s y
  obtain rfl := f.unique n
  rw [← e] at t
  exact .inr ⟨_,_,_,_,V,_,h,p.paid.1,r,u,t⟩

theorem from_last (f : First A q d j) (o : A.Ordered) (b : A g q (q+d))
    (p : LastPaid A q m H) (z : 0 < H.deg) (n : ¬ A H q (q+d))
    (c : Accounts booked A q d j) (k : Retained booked A) (w : PrivateRule booked A q d j)
    (y : Admissible A M C) (s : AtLast booked A q (q+d)) : ExactExit booked A q d m H := by
  have e := f.entry o p n
  exact exact_exit f o b p z n c k w ((s.read e.right z e.old k c.siblings y).routed o (f.last o))
end
end R5Z.Fee

namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Failure
noncomputable section
variable {A : Table} {q d j m : ℕ} {H h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem Ordinary.exact (k : Ordinary A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (paid : AtLast booked A q (q+d)) : ExactExit booked A q d m H := by
  have s := k.sources o
  have i := s.inspected o
  exact from_last w o b p t n (i.accounts o) s.kept (i.rule w o b) s.cap paid
end
end R5Z.Fee.Pieces
