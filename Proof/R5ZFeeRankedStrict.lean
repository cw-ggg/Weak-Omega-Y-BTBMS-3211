import R5ZFeeRankedBill
/-! 压名后两个旧末高的结余完全相等，累计严格界仍由同一前账和第一件确定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q d j m x : ℕ} {H h : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
  {R : Receipts (Packet γ β ν)} {stop : ℕ → ℕ}
local notation "booked" => book A (sheet plus z) C
local notation "charges" => sheet plus z

def byRankLimit (M : Sheet (Packet γ β ν)) (A : Table) (q : ℕ) (H : Addr) (b : Letter (Packet γ β ν)) :=
  (aboveLimit M A q H b).map (letter (rankPacket (pathOf A q).idxOf))

structure RankedHigh (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (q d : ℕ) : Prop where
  uncompressed : HighExit R A stop q d
  actual : RankedExit R A stop q d
  strict : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → ¬ A H q (q+d) →
    rendered A q (R.owed q m H) = rendered A (q+d) (R.owed (q+d) m H) ∧
    ∃ b T, R.owed q m H = mark m b :: T ∧ byRankDue R A stop q (q+d) < byRankLimit R.toSheet A q H b

theorem AtPrice.rankedHigh (k : AtPrice A q d j plus z C) (o : A.Ordered) (s : Anchors A) (f : First A q d j)
    (u : publicAt A q) (a : A h q (q+d)) (t : secondRow < h) (w : StrongChild A plus)
    (pay : DueOld A q (q+d) → Route booked A q (q+d)) (tips : TipTables A plus z) (stop : ℕ → ℕ) :
    RankedHigh booked A stop q d := by
  obtain ⟨e,r⟩ := k.rankedExit o s f u a t w pay tips stop
  refine ⟨e,r,?_⟩
  intro m H l y n
  obtain ⟨same,b,T,eq,lt⟩ := e.strict l y n
  have early := (s.positive o l.paid.1 y).2.trans_lt (Table.lt l.paid.1)
  have z := u.resolve_left early.ne'
  have v := s.active o u a t
  have m0 := (s.supplied o v a t).2
  have j0 := unrank_strict A (q+d)
  constructor
  · apply (list_strict (slot_strict j0)).injective
    rw [tips.decode_owed k.prices s o k.cap z l y (fun ⦃_⦄ => unrank_prior m0),
      tips.decode_owed k.prices s o k.cap v (f.entry o l n).right y (fun ⦃_⦄ => unrank_index),same]
  refine ⟨b,T,eq,?_⟩
  have all := (tips.local_names k.prices.legal).owed s o (k.accounts o).siblings k.cap z l y
  have one : LetterNames A charges useName q b := all (mark m b) (by rw [eq];exact List.mem_cons_self)
  have edge := tips.decode_limit k.prices s o z one (fun ⦃_⦄ => unrank_prior m0) H
  have w0 := rank_late j0 (positionOf A q) (rankedFees booked A stop (q+d))
  rw [unrank_pos m0,k.prices.decode s o tips k.cap (.inr v) (fun ⦃_⦄ => unrank_index) stop] at w0
  apply (list_strict (letter_strict (packet_strict (γ:=γ) (β:=β) (ν:=ν) j0))).lt_iff_lt.mp
  change (amount (later (positionOf A q) (rankedFees booked A stop (q+d)))).map _ <
    ((aboveLimit charges A q H b).map _).map _
  rw [← w0,edge];exact lt
end
end R5Z.Fee.Pieces
