import R5ZFeeBundleRead
/-! 开价表由逐棵副列低片计算。降序以外无需提供正价、本名界或首树查名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {i j x m f r u v : ℕ} {g h H : Addr}
    {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    {stop : ℕ → ℕ} {D : Fill γ β ν}

def quoteAll (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (f : ℕ) :=
  match principal A f with
  | none => issueBill []
  | some (m,h) => issueBill (readBundles A stop D f m h)

def SortedBodies (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) :=
  ∀ ⦃f m h⦄, Issuer A f m h → after A f < limit f m h → Bundles (readBundles A stop D f m h)
local notation "Q" => quoteAll A stop D
local notation "B" => readBundles A stop D

omit [LinearOrder γ] [OrderBot γ] in
theorem quote_at (k : Issuer A f m h) : Q f = issueBill (B f m h) := by
  rw [quoteAll,principal_iff.mpr k]

omit [LinearOrder γ] [OrderBot γ] in
theorem quote_number (o : A.Ordered) (k : Issuer A f m h) (t : after A f < limit f m h) :
    quoted (Q f) = rawTag A f m h := by
  rw [quote_at k,first_quoted,bundles_number o k t]

omit [LinearOrder γ] [OrderBot γ] in
theorem quote_initial (s : Anchors A) (o : A.Ordered) : RawFirst A Q := by
  intro r m H g z p b t v u
  have k : Issuer A (r+1) r g := ⟨(b.source p v t).2.1,v,t⟩
  rw [quote_number o k ((direct_test p b t).mp u),raw_first s o z p b t u]

theorem quote_limit (o : A.Ordered) (k : Issuer A f m h) (t : after A f < limit f m h) :
    Q f < high (positionOf A m) := by
  rw [quote_at k,issueBill,← not_le,touches]
  rintro ⟨a,V,y,b⟩
  have w : rawTag A f m h = some (label a) := by
    rw [← quote_number (stop:=stop) (D:=D) o k t,quote_at k,issueBill,quote_bill,y];rfl
  exact (raw_lt o k t w).not_ge b

theorem SortedBodies.source (r : SortedBodies A stop D) (o : A.Ordered) : PriceSource A Q := by
  intro f m h k t
  exact ⟨by rw [quote_at k];exact (r k t).sound,quote_limit o k t⟩

omit [OrderBot γ] in
theorem SortedBodies.unbill (r : SortedBodies A stop D) (k : Issuer A f m h) (t : after A f < limit f m h) :
    unbillAll (Q f) = B f m h := by rw [quote_at k,(r k t).restore]

theorem SortedBodies.material (r : SortedBodies A stop D) (k : Issuer A f m h) (t : after A f < limit f m h) :
    fromPrice A Q f = rankMaterial (unrank A m) (gather (B f m h)) := by
  rw [from_price k,if_pos t,decoded,quote_at k,issueBill,(r k t).ordered.legal.recover]

theorem SortedBodies.charged (r : SortedBodies A stop D) (o : A.Ordered)
    (k : Issuer A f m h) (t : after A f < limit f m h) (e : m ∈ pathOf A x) :
    rankPacket (priceCut A x m).idxOf (bill (fromPrice A Q f)) = issueBill (B f m h) :=
  ((r.source o).read k e t).trans (quote_at k)
end
end R5Z.Fee.Pieces
