import R5ZFeeQuoted
/-! §10.4 去掉由首败的时刻、最短周期或最晚返回根已解决的三个短返回区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q D j f d r m i : ℕ} {H h g : Addr}

def Pending (q D j f d i : ℕ) := j+D < i+d ∨ (j+D = i+d ∧ (D < d ∨ D = d ∧ f ≤ q))

theorem pending_over (w : First A q D j) (e : A.Over f d i) : Pending q D j f d i := by
  rcases (w.time e).eq_or_lt with a|a
  · refine .inr ⟨a,?_⟩
    rcases (w.short e a.symm).lt_or_eq with b|rfl
    · exact .inl b
    obtain rfl := Nat.add_right_cancel a
    exact .inr ⟨rfl,w.late e⟩
  exact .inl a

theorem before_pending (w : First A q D j) (u : Pending q D j f d i → ¬ A.Over f d i) :
    ¬ A.Over f d i := fun e => u (pending_over w e) e

variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] {z : ℕ → Material γ β ν}

structure Remaining (A : Table) (q D j : ℕ) (z : ℕ → Material γ β ν) : Prop where
  direct : ∀ ⦃r m H g⦄, LastPaid A r m H → 0 < H.deg → Band A H r g → Continued A (r+1) g →
    A.Return r (r+1) → LastPaid A (r+1) m H → Pending q D j r 1 (r+1) → ¬ A.Over r 1 (r+1)
  low : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → Pending q D j r d (r+1) → ¬ A.Over r d (r+1)
  same : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → LastPaid A (r+d+1) (r+d) (g.map (push r d)) →
    (∀ i, i ≤ r+1+lowSpan A (r+d) H → Pending q D j r d i → ¬ A.Over r d i) ∧
    (Quiet A (r+d) (r+d) ground (initial H (r+d)) →
      Matched (sections A (r+d) H) ((sections A r H).map (moveWord r d))
        (cells (z (r+d+1))) (cells (z (r+1))))
  twins : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h →
    ∀ i, i ≤ f + spanLength A (f+d) m h → Pending q D j f d i → ¬ A.Over f d i
  each : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) → col A f = col A (f+d) →
    after A f < limit f m h → after A (f+d) < limit (f+d) m h →
    Matched (mirrors A (f+d) m h) ((mirrors A f m h).map (moveWord f d))
      (cells (z (f+d))) (cells (z f))

theorem Remaining.short (k : Remaining A q D j z) (w : First A q D j) : ShortChecks A z := by
  constructor
  · intro r m H g p t b u y l;exact before_pending w (k.direct p t b u y l)
  · intro r m H g d p t b u y l v a e;exact before_pending w (k.low p t b u y l v a e)
  intro r m H g d p t b u y l v a e n
  obtain ⟨s,c⟩ := k.same p t b u y l v a e n
  exact ⟨fun i l => before_pending w (s i l),c⟩

variable [OrderBot γ] [OrderBot β] [OrderBot ν] {K : ℕ → Packet γ β ν}

theorem Remaining.prices (k : Remaining A q D j (fromPrice A K)) (w : First A q D j) (p : PriceSource A K) :
    Prices A (pricePlus A) (fromPrice A K) := by
  refine ⟨p.legal,fun ⦃_ _ _⦄ => p.individual,?_,k.each⟩
  intro f m d h u y l v a i b
  exact before_pending w (k.twins u y l v a i b)
end
end R5Z.Fee.Pieces
