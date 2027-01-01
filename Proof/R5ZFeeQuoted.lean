import R5ZFeePriceSource
/-! 仅就压名私价第一头检验第一副列的真实末次行父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces
open Classical OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Outer
noncomputable section
variable {γ β ν : Type} {A : Table} {q f r x m i d j : ℕ} {H h g : Addr} {K : ℕ → Packet γ β ν}

def quoted (K : Packet γ β ν) := (ofLex K).1.head?.map (fun a => (ofLex (ofLex (ofLex a).1).1).1)

def RawFirst (A : Table) (K : ℕ → Packet γ β ν) := ∀ ⦃r m H g⦄, A publicRow 2 r → LastPaid A r m H →
    Band A H r g → 0 < g.deg → LastPaid A (r+1) r g → Quiet A r r ground (initial H r) →
    quoted (K (r+1)) = (firstTag A r H).map (rankTag (pathOf A r).idxOf)

theorem firstTag_decode (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (u : Quiet A r r ground (initial H r)) :
    ((firstTag A r H).map (rankTag (pathOf A r).idxOf)).map (rankTag (unrank A r)) = firstTag A r H := by
  rw [firstTag]
  cases e : (firstList A r H).getLast? with
  | none => rfl
  | some i =>
    have l := (firstList_last s o z p t u e).2
    rw [Option.map_some,Option.map_some,Option.map_some,Option.some.injEq]
    apply tag_back
    have v : (2*i + if A publicRow 2 (r+3) then 1 else 0) / 2 = i := by split <;> omega
    rw [v,unrank_index l]

theorem quote_rank (σ : ℕ → ℕ) (K : Packet γ β ν) : quoted (rankPacket σ K) = (quoted K).map (rankTag σ) := by
  simp only [quoted,rankPacket,pair,ofLex_toLex]
  cases (ofLex K).1 <;> rfl

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]

omit [LinearOrder γ] [OrderBot γ] in
theorem quote_bill (s : Material γ β ν) : quoted (bill s) = (ofLex s).1.head?.map label := by
  simp only [quoted,bill,ofLex_toLex]
  cases (ofLex s).1 <;> rfl

theorem PriceSource.start (k : PriceSource A K) (v : RawFirst A K) (s : Anchors A) (o : A.Ordered)
    (z : A publicRow 2 r) (p : LastPaid A r m H) (b : Band A H r g) (t : 0 < g.deg)
    (e : LastPaid A (r+1) r g) (u : Quiet A r r ground (initial H r)) : FirstTag A r H (fromPrice A K (r+1)) := by
  have w : Issuer A (r+1) r g := ⟨(b.source p e t).2.1,e,t⟩
  have y := (direct_test p b t).mp u
  rw [FirstTag,← quote_bill,from_price w,if_pos y,(k w y).1.decoded_bill,quote_rank,v z p b t e u]
  exact firstTag_decode s o z p (t.trans_le (b.le p)) u
end
end R5Z.Fee.Pieces
