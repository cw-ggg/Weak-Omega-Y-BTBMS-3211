import R5ZFeePublicPeer
/-! 去两裸后全部实际付款父可在有序次行名表上查到。主点借用的首低子和越私段后费也在内。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}
local notation "booked" => book A M C

theorem published_named (s : Anchors A) (o : A.Ordered) (siblings : M.Siblings A) (cap : Admissible A M C)
    (z : A publicRow 2 x) (t : secondRow ≤ b) (stop : ℕ → ℕ) :
    Named A x x (published booked A stop b x) := by
  have base := later_named (ok:=(b < ·)) s o siblings cap z (fun ⦃_ _⦄ a e => a.trans_le e)
    (fun ⦃_⦄ a => t.trans_lt a) (q:=x) (fun ⦃_ _⦄ _ y => Table.lt y)
  rw [published]
  cases e : principal A x with
  | none => exact base
  | some p =>
    obtain ⟨m,H⟩ := p
    have k := principal_iff.mp e
    have y := k.last.paid.1
    have u := (s.positive o y k.positive).1
    dsimp only
    split
    · split
      next l =>
        obtain ⟨g,v,_,w,_⟩ := l.2
        have a := (s.positive o v.bit w).1
        have pub := s.peer o z y v.bit u a
        have bound := later_named (ok:=(b < ·)) s o siblings cap pub (fun ⦃_ _⦄ a e => a.trans_le e)
          (fun ⦃_⦄ a => t.trans_lt a) (q:=m+1)
          (fun ⦃_ _⦄ f b => Nat.lt_succ_iff.mpr (k.before_payer l.1 (first_lt.trans (t.trans_lt f)) b))
        exact bound.peer s o z y v.bit u a
      exact base
    rw [privatePay]
    apply Named.add (own_named k _ _ (s.supplied o z y u).2)
    split
    next l =>
      have q := l.2.2.bit
      have a := s.group o y k.positive
      have pub := s.peer o z y q u a
      have bound := later_named (ok:=(low H m < ·)) s o siblings cap pub (fun ⦃_ _⦄ a e => a.trans_le e)
        (fun ⦃_⦄ e => a.trans e) (q:=m+1)
        (fun ⦃_ _⦄ f b => Nat.lt_succ_iff.mpr (k.shared l.1 l.2.1 b (first_lt.trans (a.trans f))))
      exact bound.peer s o z y q u a
    intro _ y;contradiction

namespace Pieces
variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {D : Cash (Packet γ β ν)}
local notation "realBook" => book A (sheet plus z) D

theorem Prices.named (k : Prices A plus z) (o : A.Ordered) (s : Anchors A)
    (cap : Admissible A (sheet plus z) D) (v : A publicRow 2 x) (stop : ℕ → ℕ) :
    Named A x x (published realBook A stop secondRow x) := by
  have y := twin_siblings o (accepts k.names) (k.twins o)
  exact published_named s o y cap v le_rfl stop
end Pieces
end
end R5Z.Fee
