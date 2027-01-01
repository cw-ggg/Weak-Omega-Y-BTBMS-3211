import R5ZFeeUnresolved
/-! §10.5 的压名私价入口。首败短返回只查未由优先次序排除的时距。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d j f r m i : ℕ} {H h g : Addr}
    {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
    [LinearOrder ν] [OrderBot ν] {K : ℕ → Packet γ β ν} {C : Cash (Packet γ β ν)}

def priceSheet (A : Table) (K : ℕ → Packet γ β ν) := sheet (pricePlus A) (fromPrice A K)

def priceBook (A : Table) (K : ℕ → Packet γ β ν) := book A (priceSheet A K) (emptyCash _)

structure RawChecks (A : Table) (q d j : ℕ) (K : ℕ → Packet γ β ν) : Prop where
  issued : PriceSource A K
  initial : RawFirst A K
  rest : Remaining A q d j (fromPrice A K)
  cellsAt : ∀ ⦃r m H g⦄, Entry A q d j r m H → r+1 < j → 0 < H.deg → 0 < g.deg →
    Band A H r g → Band A H (r+d) (g.map (push q d)) → LastPaid A (r+1) r g →
    LastPaid A (r+d+1) (r+d) (g.map (push q d)) → A publicRow 2 r → A publicRow 2 (r+d) →
    Quiet A q r ground (Fee.initial H r) → Quiet A (q+d) (r+d) ground (Fee.initial H (r+d)) →
    Matched ((sections A r H).map (moveWord q d)) (sections A (r+d) H)
      (cells (fromPrice A K (r+1))) (cells (fromPrice A K (r+d+1)))

namespace RawChecks
variable (k : RawChecks A q d j K) (w : First A q d j) (o : A.Ordered) (s : Anchors A)
include k w o s

theorem atPrice (c : Admissible A (priceSheet A K) C) : AtPrice A q d j (pricePlus A) (fromPrice A K) C := by
  refine ⟨k.rest.prices w k.issued,c,k.rest.short w,fun ⦃_ _ _ _⦄ => k.issued.start k.initial s o,?_⟩
  intro r m H g p
  exact k.cellsAt p.entry p.next p.pos p.level p.left p.right p.endL p.endR

theorem ranked (v : publicAt A q) (a : A h q (q+d)) (t : secondRow < h)
    (c : Admissible A (priceSheet A K) C)
    (pay : DueOld A q (q+d) → Route (book A (priceSheet A K) C) A q (q+d)) (stop : ℕ → ℕ) :
    RankedHigh (book A (priceSheet A K) C) A stop q d :=
  (k.atPrice w o s c).rankedHigh o s w v a t (price_child A) pay k.issued.tables stop
end RawChecks

theorem original_first {word : Expr} (prefix3 : word.val.take 3 = [1,2,4]) (w : First (code word) q d j)
    (top : SlotMax (code word) (q+d) q g) (t : secondRow < g) (v : publicAt (code word) q)
    (k : RawChecks (code word) q d j K) (p : LastPaid (code word) q m H) (pos : 0 < H.deg)
    (n : ¬ code word H q (q+d)) :
    (priceBook (code word) K).owed q m H ≤ (priceBook (code word) K).owed (q+d) m H :=
  (k.atPrice w (code_order _) (relative prefix3) (empty_ok _ _)).first
    (code_order _) (relative prefix3) w v top.bit t p pos n

theorem original_high {word : Expr} (prefix3 : word.val.take 3 = [1,2,4]) (w : First (code word) q d j)
    (top : SlotMax (code word) (q+d) q g) (t : secondRow < g) (v : publicAt (code word) q)
    (k : RawChecks (code word) q d j K)
    (pay : DueOld (code word) q (q+d) → Route (priceBook (code word) K) (code word) q (q+d)) (stop : ℕ → ℕ) :
    RankedHigh (priceBook (code word) K) (code word) stop q d :=
  k.ranked w (code_order _) (relative prefix3) v top.bit t (empty_ok _ _) pay stop
end
end R5Z.Fee.Pieces
