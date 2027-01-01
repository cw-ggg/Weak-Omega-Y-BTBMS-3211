import R5ZFeeDetect
/-! §§10.5–6 在同一张完整表上的两项首败结论。 -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {q f r d j m : ℕ} {H g h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}

local notation "booked" => book A (sheet plus z) C

/-- 只看一枚主发出，转回首差归纳所用的名次检验。 -/
theorem identified (k : Prices A plus z) (p : LastPaid A r m H) (s : Band A H r g)
    (t : 0 < g.deg) (v : LastPaid A (r+1) r g)
    (l : Quiet A r r ground (initial H r) → Labels A r H (z (r+1))) :
    Identification A r H plus (z (r+1)) := by
  have u := k.individual (show Issuer A (r+1) r g from ⟨(s.source p v t).2.1,v,t⟩)
  have e := direct_test p s t
  exact ⟨fun n => u.exceptional (mt e.mpr n),fun y => ⟨(u.openPrice (e.mp y)).1,l y⟩⟩

structure Sources (A : Table) (q d j : ℕ) (plus : ℕ → Prop) (z : ℕ → Material γ β ν)
    (C : Cash (Packet γ β ν)) : Prop where
  prices : Prices A plus z
  cap : Admissible A (sheet plus z) C
  kept : Retained (book A (sheet plus z) C) A
  labels : ∀ ⦃r m H g⦄, LastPaid A r m H → Band A H r g → 0 < g.deg → LastPaid A (r+1) r g →
    Quiet A r r ground (initial H r) → Labels A r H (z (r+1))
  each : ∀ ⦃r m H g⦄, Couple (book A (sheet plus z) C) A q d j r m H g →
    Quiet A q r ground (initial H r) → Quiet A (q+d) (r+d) ground (initial H (r+d)) →
    Matched ((sections A r H).map (moveWord q d)) (sections A (r+d) H)
      (cells (z (r+1))) (cells (z (r+d+1)))

theorem Sources.inspected (k : Sources A q d j plus z C) (o : A.Ordered) : Inspected A q d j plus z C := by
  refine ⟨k.prices.names,k.prices.twins o,k.cap,k.kept,k.prices.legal,?_,k.each⟩
  intro r m H g b
  have t := b.level
  have v : 0 < (g.map (OneY.Normalization.push q d)).deg := by rw [Addr.deg_map];exact t
  exact ⟨identified k.prices b.entry.left b.left t b.endL (k.labels b.entry.left b.left t b.endL),
    identified k.prices b.entry.right b.right v b.endR (k.labels b.entry.right b.right v b.endR)⟩

/-- (10.6) 两端各自截止，完全不查本次 B 路径。 -/
theorem Sources.first (k : Sources A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d)) :
    (booked).owed q m H ≤ (booked).owed (q+d) m H := (k.inspected o).first w o b p t n

/-- (10.7) 只加实际最后晚父的当次路径，不另假设前账对齐、首次欠额上界或旧余字大小。 -/
theorem Sources.exit (k : Sources A q d j plus z C) (w : First A q d j) (o : A.Ordered)
    (b : A h q (q+d)) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (path : Crossing booked A q (q+d)) : ExactExit booked A q d m H := by
  have i := k.inspected o
  exact exact_exit w o b p t n (i.accounts o) k.kept (i.rule w o b) path.routed
end
end R5Z.Fee.Pieces
