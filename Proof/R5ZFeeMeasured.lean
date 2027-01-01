import R5ZFeeRelativeTrial
/-! 直接在原生相对头的公用门 B 上运行 (10.6) 的私价归纳。转交见证由两端各自的 Q₀、Q 给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2150000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure
noncomputable section
variable {A B : Table} {q r d j x i m : ℕ} {H h g : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "R" => book A (sheet plus z) C

theorem Inspected.measured (i : Inspected A q d j plus z C) (f : First A q d j) (o : A.Ordered)
    (s : Anchors A) (b : A h q (q+d)) : PrivateRule R A q d j := by
  intro r m H g p ih
  obtain ⟨B,w⟩ := f.forecast
  obtain ⟨a,t⟩ := i.recognize p
  have v := unfilled_left w p a t
  have l := (a.read p.entry.fromQ).mp v
  have u := (t.read (Nat.add_le_add_right p.entry.fromQ d)).mp p.openR
  have y := i.localFees p l u
  refine ⟨v,?_⟩
  rcases y.prices (i.sorted _) (section_order f o p.entry p.next p.pos l u) with e|⟨e,m⟩
  · exact .inl e
  have c := reopen_actual f o i.retained p v.1 l u m w (i.accounts o).siblings i.paid
    first_lt.le (s.gap o p.entry.left.paid.1 p.pos) first_lt.le (s.gap o p.entry.right.paid.1 p.pos)
  exact .inr ⟨e,c.forward w (i.accounts o) f o b p.entry p.next ih⟩

theorem Ordinary.measured (k : Ordinary A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (s : Anchors A) (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d)) :
    (R).owed q m H ≤ (R).owed (q+d) m H ∧
    (Route R A q (q+d) → ExactExit R A q d m H) := by
  have i := (k.sources o).inspected o
  have a := i.accounts o
  have rule := i.measured w o s b
  exact ⟨a.first w o b rule p t n,local_exit w o b p t n a i.retained rule i.paid⟩

theorem Ordinary.publicPayment (k : Ordinary A q d j plus z C) (o : A.Ordered) (s : Anchors A)
    (p : LastPaid A r m H) (t : 0 < H.deg) (v : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (u : Unfilled R r ((R).name r))
    {stop : ℕ → ℕ} (st : stop (r+1) = Fee.post A r H) : LowPayment R A stop secondRow r H :=
  k.payment o p t v l w u st first_lt.le (s.gap o p.paid.1 t)
end
end R5Z.Fee.Pieces
