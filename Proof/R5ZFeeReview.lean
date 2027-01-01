import R5ZFeeBodyCheck
/-! 原表只对首败优先次序留下的短返回提出局部检查。真私段按每一个非空目标低片检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2550000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d j r i m f z : ℕ} {g h H : Addr} {γ β ν : Type}
  [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
  {D : Fill γ β ν}

structure BodyReview (A : Table) (q L j : ℕ) (D : Fill γ β ν) : Prop where
  sorted : SortedBodies A (priceStop A) D
  siblings : SiblingRead A D
  direct : ∀ ⦃r m H g⦄, LastPaid A r m H → 0 < H.deg → Band A H r g → Continued A (r+1) g →
    A.Return r (r+1) → LastPaid A (r+1) m H → Pending q L j r 1 (r+1) → ¬ A.Over r 1 (r+1)
  low : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → Pending q L j r d (r+1) → ¬ A.Over r d (r+1)
  same : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → LastPaid A (r+d+1) (r+d) (g.map (push r d)) →
    (∀ i, i ≤ r+1+lowSpan A (r+d) H → Pending q L j r d i → ¬ A.Over r d i) ∧
    (Quiet A (r+d) (r+d) ground (initial H (r+d)) →
      PieceCheck (sections A (r+d) H) ((sections A r H).map (moveWord r d))
        (portions A D (r+d+1) (r+d) (g.map (push r d))) (portions A D (r+1) r g))
  twins : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h →
    ∀ i, i ≤ f + spanLength A (f+d) m h → Pending q L j f d i → ¬ A.Over f d i
  primary : ∀ ⦃r m H g⦄, Entry A q L j r m H → r+1 < j → 0 < H.deg → 0 < g.deg →
    Band A H r g → Band A H (r+L) (g.map (push q L)) → LastPaid A (r+1) r g →
    LastPaid A (r+L+1) (r+L) (g.map (push q L)) → A publicRow 2 r → A publicRow 2 (r+L) →
    Quiet A q r ground (initial H r) → Quiet A (q+L) (r+L) ground (initial H (r+L)) →
    PieceCheck ((sections A r H).map (moveWord q L)) (sections A (r+L) H)
      (portions A D (r+1) r g) (portions A D (r+L+1) (r+L) (g.map (push q L)))

theorem band_parts (k : SortedBodies A (priceStop A) D) (p : LastPaid A r m H)
    (b : Band A H r g) (v : 0 < g.deg) (e : LastPaid A (r+1) r g) (u : Quiet A r r ground (initial H r)) :
    Hollow (sections A r H) (portions A D (r+1) r g) ∧
      cells (fromPrice A (quoteBody A D) (r+1)) = (portions A D (r+1) r g).map asCell := by
  rw [← mirrored_sections p b v u]
  exact ⟨hollow_issued _ _ _ _ _,k.expanded ⟨(b.source p e v).2.1,e,v⟩ ((direct_test p b v).mp u)⟩

theorem BodyReview.remaining (k : BodyReview A q d j D) :
    Remaining A q d j (fromPrice A (quoteBody A D)) := by
  refine ⟨k.direct,k.low,?_,k.twins,fun ⦃_ _ _ _⦄ => k.siblings.matching k.sorted⟩
  intro r m H g L p n b l e v u t a y
  obtain ⟨c,w⟩ := k.same p n b l e v u t a y
  refine ⟨c,fun z => ?_⟩
  obtain ⟨s,x⟩ := band_parts k.sorted p b v e u
  obtain ⟨s',x'⟩ := band_parts k.sorted a (return_band p b a y) (by rw [Addr.deg_map];exact v) y z
  rw [x,x'];exact (w z).matched s' (s.move _ _)

theorem BodyReview.raw (k : BodyReview A q d j D) (s : Anchors A) (o : A.Ordered) :
    RawChecks A q d j (quoteBody A D) := by
  refine ⟨k.sorted.source o,quote_initial s o,k.remaining,?_⟩
  intro r m H g p l t v b b' e e' w w' u u'
  obtain ⟨a,x⟩ := band_parts k.sorted p.left b v e (self_quiet p.fromQ u)
  obtain ⟨a',x'⟩ := band_parts k.sorted p.right b' (by rw [Addr.deg_map];exact v) e'
    (self_quiet (Nat.add_le_add_right p.fromQ d) u')
  rw [x,x'];exact (k.primary p l t v b b' e e' w w' u u').matched (a.move _ _) a'
end
end R5Z.Fee.Pieces
