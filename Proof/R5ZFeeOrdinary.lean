import R5ZFeeCarried
/-! 从局部短返回及私段逐件检验推出首件留存，再接首败两式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q f r d j m : ℕ} {H g h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}

local notation "booked" => book A (sheet plus z) C

/-- 首格相同才需后续私段。主点与第一真低接都取自整张原表。 -/
structure ShortChecks (A : Table) (z : ℕ → Material γ β ν) : Prop where
  direct : ∀ ⦃r m H g⦄, LastPaid A r m H → 0 < H.deg → Band A H r g → Continued A (r+1) g →
    A.Return r (r+1) → LastPaid A (r+1) m H → ¬ A.Over r 1 (r+1)
  low : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → ¬ A.Over r d (r+1)
  same : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → LastPaid A (r+d+1) (r+d) (g.map (push r d)) →
    LowCheck A r d H ∧ (Quiet A (r+d) (r+d) ground (initial H (r+d)) →
      Matched (sections A (r+d) H) ((sections A r H).map (moveWord r d))
        (cells (z (r+d+1))) (cells (z (r+1))))

theorem Prices.quiet (k : Prices A plus z) (p : LastPaid A r m H) (s : Band A H r g)
    (t : 0 < g.deg) (v : LastPaid A (r+1) r g) (u : Unfilled booked r ((booked).name r)) :
    Quiet A r r ground (initial H r) := by
  have a := k.individual (show Issuer A (r+1) r g from ⟨(s.source p v t).2.1,v,t⟩)
  apply (direct_test p s t).mpr
  by_contra n
  have y := u.2
  change bill (z (r+1)) < high r at y
  rw [a.exceptional n u.1,at_name] at y
  exact (lt_irrefl _ y).elim

theorem ShortChecks.checked (k : ShortChecks A z) (p : Prices A plus z) (o : A.Ordered) :
    ShortRows booked A := by
  constructor
  · intro r m H g a d h t b f ret paid
    cases f with
    | direct step cont _ =>
      obtain rfl := Nat.add_left_cancel step
      exact k.direct h t b cont ret paid
    | low step lead pos low _ => exact k.low h t b step lead pos (p.quiet h b pos lead low) ret paid
  intro r m H g d h t b l last pos y ret right rr j e
  obtain ⟨_,v⟩ := (link_iff.mp l).1
  have u : 0 < d := by have := Table.lt v.atRoot.bit;omega
  have entry : Entry A r d (r+1) r m H := ⟨le_rfl,Nat.lt_succ_self _,Table.lt h.paid.1,
    ceiling_of_paid right.paid (Table.lt h.paid.1),h,right⟩
  have a := p.quiet h b pos last y
  obtain ⟨n,matches'⟩ := k.same h t b l last pos a ret right rr
  have lt := Table.bound rr.paid.1
  have q := lower_test o ret u lt e n entry t a
  have order := lower_order o ret u lt e n entry t a q
  have pos' : 0 < (g.map (push r d)).deg := by rw [Addr.deg_map];exact pos
  have f := p.individual (show Issuer A (r+d+1) (r+d) (g.map (push r d)) from
    ⟨(j.source right rr pos').2.1,rr,pos'⟩)
  have a0 := (f.openPrice ((direct_test right j pos').mp q)).1
  have m0 := (matches' q).prices (p.legal _) order
  exact ⟨a0,m0.elim le_of_lt (fun e => e.1.le)⟩

theorem ShortChecks.kept (k : ShortChecks A z) (p : Prices A plus z) (o : A.Ordered)
    (cap : Admissible A (sheet plus z) C) : Fee.Retained booked A :=
  carried o (twin_siblings o (accepts p.names) (p.twins o)) cap (fun _ => bill_pos _) (k.checked p o)

structure Ordinary (A : Table) (q d j : ℕ) (plus : ℕ → Prop) (z : ℕ → Material γ β ν)
    (C : Cash (Packet γ β ν)) : Prop where
  prices : Prices A plus z
  cap : Admissible A (sheet plus z) C
  short : ShortChecks A z
  labels : ∀ ⦃r m H g⦄, LastPaid A r m H → Band A H r g → 0 < g.deg → LastPaid A (r+1) r g →
    Quiet A r r ground (initial H r) → Labels A r H (z (r+1))
  each : ∀ ⦃r m H g⦄, Couple (book A (sheet plus z) C) A q d j r m H g →
    Quiet A q r ground (initial H r) → Quiet A (q+d) (r+d) ground (initial H (r+d)) →
    Matched ((sections A r H).map (moveWord q d)) (sections A (r+d) H)
      (cells (z (r+1))) (cells (z (r+d+1)))

theorem Ordinary.sources (k : Ordinary A q d j plus z C) (o : A.Ordered) : Sources A q d j plus z C :=
  ⟨k.prices,k.cap,k.short.kept k.prices o k.cap,k.labels,k.each⟩

theorem Ordinary.first (k : Ordinary A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d)) :
    (booked).owed q m H ≤ (booked).owed (q+d) m H := (k.sources o).first w o b p t n

theorem Ordinary.exit (k : Ordinary A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (path : Crossing booked A q (q+d)) : ExactExit booked A q d m H :=
  (k.sources o).exit w o b p t n path
end
end R5Z.Fee.Pieces
