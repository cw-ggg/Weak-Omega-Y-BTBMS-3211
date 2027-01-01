import R5ZFeeHollow
/-! 同底父同列的实际低片反向逐份核查。试写根以后的同胞返回由局部许可给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d j r i u v m f z : ℕ} {g h H : Addr} {γ β ν : Type}
  [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
  {D : Fill γ β ν}

def quoteBody (A : Table) (D : Fill γ β ν) := quoteAll A (priceStop A) D

def portions (A : Table) (D : Fill γ β ν) := openedBodies A (priceStop A) D

def SiblingRead (A : Table) (D : Fill γ β ν) :=
  ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) → col A f = col A (f+d) →
    after A f < limit f m h → after A (f+d) < limit (f+d) m h →
    PieceCheck (mirrors A (f+d) m h) ((mirrors A f m h).map (moveWord f d))
      (portions A D (f+d) m h) (portions A D f m h)

def BeforeLocal (A : Table) (z : ℕ) :=
  ∀ ⦃f m d h⦄, Issuer A f m h → f < z → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h → BeforeExit A f m d h

theorem SiblingRead.matching (p : SiblingRead A D) (k : SortedBodies A (priceStop A) D)
    (a : Issuer A f m h) (b : 0 < d) (c : Direct A m (f+d)) (e : col A f = col A (f+d))
    (t : after A f < limit f m h) (w : after A (f+d) < limit (f+d) m h) :
    Matched (mirrors A (f+d) m h) ((mirrors A f m h).map (moveWord f d))
      (cells (fromPrice A (quoteBody A D) (f+d))) (cells (fromPrice A (quoteBody A D) f)) := by
  rw [quoteBody,k.expanded (a.transfer e c) w,k.expanded a t]
  exact (p a b c e t w).matched (hollow_issued _ _ _ _ _) ((hollow_issued _ _ _ _ _).move _ _)

theorem SiblingRead.twins (x : SiblingRead A D) (k : SortedBodies A (priceStop A) D) (o : A.Ordered)
    (l : Local A z) (b : BeforeLocal A z) : Twins (priceSheet A (quoteBody A D)) A := by
  have s := k.source o
  apply Prices.twins (z:=fromPrice A (quoteBody A D)) _ o
  refine ⟨s.legal,fun ⦃_ _ _⦄ => s.individual,?_,fun ⦃_ _ _ _⦄ => x.matching k⟩
  intro f m d h a y t w e
  rcases lt_or_ge f z with e0|e0
  · exact b a e0 y t w e
  exact fun _ _ => l e0

theorem return_band (p : LastPaid A r m H) (b : Band A H r g) (w : LastPaid A (r+d) m H)
    (n : LastPaid A (r+d+1) (r+d) (g.map (push r d))) : Band A H (r+d) (g.map (push r d)) := by
  have v : Entry A r d (r+1) r m H := ⟨le_rfl,Nat.lt_succ_self _,Table.lt p.paid.1,
    ceiling_of_paid w.paid (Table.lt p.paid.1),p,w⟩
  refine (early_band v b ⟨n.paid.1,fun ⦃_⦄ r => n.high r⟩ ?_ le_rfl).1
  have a := (shiftMono r d).monotone b.reach
  rw [Addr.map_tip,early_map p.paid.1 (Table.lt p.paid.1),push_at] at a;exact a

theorem self_quiet (l : q ≤ r) (b : Quiet A q r ground (initial H r)) : Quiet A r r ground (initial H r) :=
  ⟨b.bottom,b.ended,fun a h z ⦃_ _⦄ t => b.silent a h z (l.trans t)⟩
end
end R5Z.Fee.Pieces
