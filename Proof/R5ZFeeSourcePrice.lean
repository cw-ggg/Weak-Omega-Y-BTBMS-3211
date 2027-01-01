import R5ZFeeWithin
/-! 按每一枚主发出单独检查原始来源，导出两项原价约束。 -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {q f d j m : ℕ} {H h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν]
  {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}

structure Issuer (A : Table) (f m : ℕ) (h : Addr) : Prop where
  direct : Direct A m f
  last : LastPaid A f m h
  positive : 0 < h.deg

theorem Issuer.transfer (k : Issuer A f m h) (e : col A f = col A (f+d))
    (a : Direct A m (f+d)) : Issuer A (f+d) m h := by
  have b := k.last.paid
  rw [e] at b
  refine ⟨a,⟨b,?_⟩,k.positive⟩
  intro i g v
  change col A (f+d) g i at v
  rw [← e] at v;exact k.last.high v

/-- 每个主点只查自己，允许一次恰达本名却未饱和的空双裸。 -/
structure Decision (A : Table) (f m : ℕ) (h : Addr) (plus : ℕ → Prop) (s : Material γ β ν) : Prop where
  exceptional : ¬ after A f < limit f m h → ¬ plus f → s = emptyName m
  openPrice : after A f < limit f m h → ¬ plus f ∧ ¬ Late m s

structure Prices (A : Table) (plus : ℕ → Prop) (z : ℕ → Material γ β ν) : Prop where
  legal : ∀ i, Legal (z i)
  individual : ∀ ⦃f m h⦄, Issuer A f m h → Decision A f m h plus (z f)
  returns : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h → BeforeExit A f m d h
  each : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) → col A f = col A (f+d) →
    after A f < limit f m h → after A (f+d) < limit (f+d) m h →
    Matched (mirrors A (f+d) m h) ((mirrors A f m h).map (moveWord f d))
      (cells (z (f+d))) (cells (z f))

theorem Decision.max (k : Decision A f m h plus (z f)) (a : ¬ plus f) :
    ¬ Late m (z f) ∨ z f = emptyName m := by
  by_cases u : after A f < limit f m h
  · exact .inl (k.openPrice u).2
  exact .inr (k.exceptional u a)

theorem Prices.names (k : Prices A plus z) : FitsName A plus z :=
  fun ⦃_ _ _⦄ d l p => (k.individual ⟨d,l,p⟩).max

theorem Prices.twins (k : Prices A plus z) (o : A.Ordered) : Twins (sheet plus z) A := by
  intro m f u h d e l t b p n
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have v : 0 < g := by omega
  have a : Issuer A f m h := ⟨d,b,p⟩
  have w := k.individual a
  have y := k.individual (a.transfer t e)
  change (plus (f+g) → high m ≤ bill (z f)) ∧ (¬ plus (f+g) → bill (z (f+g)) ≤ bill (z f))
  by_cases u : after A f < limit f m h
  · obtain ⟨w',q⟩ := before_exit o b.paid.1 t v (k.returns a v e t u) u
    have u' := (y.openPrice w').1
    have r := (k.each a v e t u w').prices (k.legal _) q
    exact ⟨fun e => (u' e).elim,fun _ => r.elim le_of_lt (fun z => z.1.le)⟩
  rw [w.exceptional u n,at_name]
  refine ⟨fun _ => le_rfl,fun p => ?_⟩
  rcases y.max p with t|t
  · exact (lt_of_not_ge (mt touches.mp t)).le
  rw [t,at_name]
end
end R5Z.Fee.Pieces
