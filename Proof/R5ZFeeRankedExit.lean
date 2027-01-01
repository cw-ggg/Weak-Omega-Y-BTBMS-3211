import R5ZFeeRankScan
/-! §10.5 公用根和落点按各自的真名次存放。两端的未扣实串可直接按压名的费用查询。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m x : ℕ} {H h : Addr} {σ : ℕ → ℕ}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
  {R : Receipts (Packet γ β ν)} {stop : ℕ → ℕ}
local notation "booked" => book A (sheet plus z) C

theorem Prices.decode (p : Prices A plus z) (s : Anchors A) (o : A.Ordered)
    (k : TipTables A plus z) (c : Admissible A (sheet plus z) C) (v : publicAt A q)
    (l : ∀ ⦃i⦄, i ∈ pathOf A q → σ ((pathOf A q).idxOf i) = i) (stop : ℕ → ℕ) :
    (rankedFees booked A stop q).map (rankSlot σ) = published booked A stop secondRow q := by
  rcases v with rfl|v
  · have n : principal A 2 = none := by
      cases e : principal A 2 with
      | none => rfl
      | some y =>
        obtain ⟨m,h⟩ := y
        have b := principal_iff.mp e
        exact ((s.positive o b.last.paid.1 b.positive).2.not_gt (Table.lt b.last.paid.1)).elim
    rw [rankedFees,published,n];change (rendered A 2 (aboveBare booked A 2)).map _ = aboveBare booked A 2
    rw [s.noBare o];rfl
  have y := twin_siblings o (accepts p.names) (p.twins o)
  have a := (k.local_names p.legal).public_names s o y c v le_rfl stop
  exact rendered_back (p.named o s c v stop) (fun t b _ l => (a t b l).1) l

def byRankDue (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (q x : ℕ) :=
  amount (later (positionOf A q) (rankedFees R A stop x))

def byRankRest (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (q x : ℕ) :=
  earlier (positionOf A q) (rankedFees R A stop x)

structure RankedExit (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (q d : ℕ) : Prop where
  query : byRankRest R A stop q (q+d) = scan (byRankDue R A stop q (q+d)) [] (rankedFees R A stop q)
  needs : DueOld A q (q+d) ↔ byRankDue R A stop q (q+d) < amount (rankedFees R A stop q)
  closed : ¬ DueOld A q (q+d) → byRankRest R A stop q (q+d) = []

omit [OrderBot γ] [OrderBot β] [OrderBot ν] in
theorem byRank_exit (w : PublicExit R A stop q d) (s : StrictMono σ)
    (u : σ (positionOf A q) = q)
    (a : (rankedFees R A stop q).map (rankSlot σ) = published R A stop secondRow q)
    (b : (rankedFees R A stop (q+d)).map (rankSlot σ) = published R A stop secondRow (q+d)) :
    RankedExit R A stop q d := by
  have e := rank_early s (positionOf A q) (rankedFees R A stop (q+d))
  have l := rank_late s (positionOf A q) (rankedFees R A stop (q+d))
  rw [u,b] at e l
  have f := rank_amount s (rankedFees R A stop q)
  rw [a] at f
  have inj := (list_strict (slot_strict (γ:=γ) (β:=β) (ν:=ν) s)).injective
  constructor
  · apply inj
    rw [byRankRest,← e,← rank_scan s,byRankDue,← l,a];exact w.query
  · rw [w.needs,publicDue,l,f,(list_strict (letter_strict (packet_strict (γ:=γ) (β:=β) (ν:=ν) s))).lt_iff_lt]
    rfl
  intro n
  apply inj
  rw [byRankRest,← e];exact w.closed n

theorem AtPrice.rankedExit (k : AtPrice A q d j plus z C) (o : A.Ordered) (s : Anchors A) (f : First A q d j)
    (u : publicAt A q) (a : A h q (q+d)) (t : secondRow < h) (w : StrongChild A plus)
    (pay : DueOld A q (q+d) → Route booked A q (q+d)) (tips : TipTables A plus z) (stop : ℕ → ℕ) :
    HighExit booked A stop q d ∧ RankedExit booked A stop q d := by
  have y := k.highExit o s f u a t w pay stop
  have b := s.active o u a t
  have m := (s.supplied o b a t).2
  exact ⟨y,byRank_exit y.actual (unrank_strict A (q+d)) (unrank_pos m)
    (k.prices.decode s o tips k.cap u (fun ⦃_⦄ => unrank_prior m) stop)
    (k.prices.decode s o tips k.cap (.inr b) (fun ⦃_⦄ => unrank_index) stop)⟩
end
end R5Z.Fee.Pieces
