import R5ZFeeInterior
/-! §§10.5–6 在晚父区内按相邻换父重查，原根处不假定任何累计上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {b g H : Addr}
    {x q v m i d j : ℕ} {M : Sheet α} {R : Receipts α} {C : Cash α}

/-- `Interior` 只在 q 与 x 的开区间上使用，且旧低行须与 x 相同。 -/
def Route (R : Receipts α) (A : Table) (q x : ℕ) :=
  ∃ v b i active, PeakLate A q x v b ∧ Next (col A x) b i ∧
    let G := query (total R A) active (face R A q x)
    Interior A q x b G ∧ G.bound v i (laterCharge R A x (b < ·))

theorem AtLast.route (k : AtLast R A q x) : Route R A q x := by
  obtain ⟨_,_,_,_,s,t,y,e⟩ := k
  exact ⟨_,_,_,_,s,t,fun ⦃_ _⦄ _ u => y u,e⟩

theorem route_of_window {act : ℕ → Prop} {fee : ℕ → Addr → Letter α}
    (p : PeakLate A q x v b) (y : Next (col A x) b i)
    (w : Physical.Window A b (total R A) (fun v => act v ∧ Between A q x b v) (face R A q x) fee)
    (s : SkipInside A q x b (total R A) act (face R A q x))
    (k : (query (total R A) act (face R A q x)).bound v i (laterCharge R A x (b < ·))) :
    Route R A q x := ⟨_,_,_,_,p,y,on_window w s,k⟩

local notation "booked" => book A M C

theorem Route.reply (k : Route booked A q x) (o : A.Ordered) (r : LastReturn A q x)
    (p : LastPaid A x m H) (l : m < q) (d : Retained booked A) (s : M.Siblings A)
    (y : Admissible A M C) : tailAt booked A q x ≤ scan (face booked A q x) [] (total booked A q) := by
  obtain ⟨v,b,i,act,t,n,c,z⟩ := k
  obtain ⟨e,j,h,start⟩ := after_late t p l d s y
  obtain rfl := n.unique h
  have low : i < q := by
    obtain ⟨a,D,f⟩ := start
    have w : tag i a ∈ tailAt booked A q x := by rw [f];exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp w).2
  rw [← e] at z
  have thru := inside_restore o r c t.late (Table.lt t.paid.1)
    (fun ⦃_ _⦄ a u => Table.branch t.paid.1 a u) low z
  exact bounded_reply (fun ⦃_ _⦄ g => query_left d s y g) thru start

theorem local_exit (f : First A q d j) (o : A.Ordered) (b : A g q (q+d))
    (p : LastPaid A q m H) (z : 0 < H.deg) (n : ¬ A H q (q+d))
    (c : Accounts booked A q d j) (k : Retained booked A) (w : PrivateRule booked A q d j)
    (y : Admissible A M C) (s : Route booked A q (q+d)) : ExactExit booked A q d m H := by
  have t := f.entry o p n
  obtain ⟨a,T,e⟩ := Advance.due_ne _ ((booked).pos _) (c.rows t z).1.valid m
  change (booked).owed q m H = tag m a::T at e
  have left := owed_desc k p z
  have right := owed_desc k t.right z
  have dir := c.first f o b w p z n
  rw [e] at left dir
  obtain ⟨v,r⟩ := physical_split (R:=booked) t.right z t.old right (c.rows t z).2.valid
  have ret := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,b⟩
  have paid := (early_paid_for ret stay M H).trans_eq v.symm
  have bound := s.reply o (f.last o) t.right t.old k c.siblings y
  rw [r,total_eq _ p z,e] at bound
  have desc : Desc (earlier q (ledger M A (q+d) H)) := (reduce_desc _).filter _
  obtain ⟨lt,eq,cut⟩ := reach (reduce_desc _) (front_parent M p) left dir (credit_desc desc right)
    (ledger_suffix M ret stay H) paid bound
  rw [front_amount] at lt
  refine ⟨⟨a,T,e,lt⟩,e.trans eq,?_⟩
  rw [r,total_eq _ p z,e];exact cut.symm
end
end R5Z.Fee

namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Failure
noncomputable section
variable {A : Table} {q d j m : ℕ} {H h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem Ordinary.localExit (k : Ordinary A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (paid : Route booked A q (q+d)) : ExactExit booked A q d m H := by
  have s := k.sources o
  have i := s.inspected o
  exact local_exit w o b p t n (i.accounts o) s.kept (i.rule w o b) s.cap paid
end
end R5Z.Fee.Pieces
