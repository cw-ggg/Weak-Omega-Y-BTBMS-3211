import R5ZFeePrivateTest
/-! 仅在未触本名的主点读给定压名价。按次行父名表反拆出整张物理价表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open Classical OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Outer
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
    [LinearOrder ν] [OrderBot ν] {A : Table} {q f r x m i d j : ℕ} {H h g : Addr}
    {K : ℕ → Packet γ β ν}

def fromPrice (A : Table) (K : ℕ → Packet γ β ν) (f : ℕ) : Material γ β ν :=
  match principal A f with
  | none => toLex ([],[])
  | some (m,h) => if after A f < limit f m h then decoded A m (K f) else emptyName m

def PriceSource (A : Table) (K : ℕ → Packet γ β ν) :=
  ∀ ⦃f m h⦄, Issuer A f m h → after A f < limit f m h → SoundPrice (K f) ∧ K f < high (positionOf A m)

theorem from_price (p : Issuer A f m h) : fromPrice A K f = if after A f < limit f m h then decoded A m (K f)
    else emptyName m := by rw [fromPrice,principal_iff.mpr p]

theorem empty_legal (m : ℕ) : Legal (emptyName (γ:=γ) (β:=β) (ν:=ν) m) := by
  intro a v
  obtain rfl := List.mem_singleton.mp v
  apply List.pairwise_singleton

theorem empty_table (A : Table) (m : ℕ) : TipTable A m (emptyName (γ:=γ) (β:=β) (ν:=ν) m) := by
  constructor
  · intro a w t y
    obtain rfl := List.mem_singleton.mp w
    obtain rfl := List.mem_singleton.mp y
    change 2*m/2 ∈ pathOf A m ++ [m];simp
  intro a V e
  have v := (List.cons.inj e).2
  rw [← v];simp

namespace PriceSource
variable (k : PriceSource A K)
include k

theorem legal (f : ℕ) : Legal (fromPrice A K f) := by
  rw [fromPrice]
  cases e : principal A f with
  | none => intro _ v;contradiction
  | some u =>
    obtain ⟨m,h⟩ := u
    dsimp only
    split
    next t => exact ((k (principal_iff.mp e) t).1.decoded_order A m).legal
    exact empty_legal _

theorem tables : TipTables A (pricePlus A) (fromPrice A K) := by
  intro f m h p _ _
  rw [from_price p]
  split
  next t => exact (k p t).1.decoded_table (k p t).2.le
  exact empty_table _ _

theorem individual (p : Issuer A f m h) : Decision A f m h (pricePlus A) (fromPrice A K f) := by
  rw [from_price p]
  constructor
  · intro n _;rw [if_neg n]
  intro y
  refine ⟨fun a => ((price_plus p).mp a).1 y,?_⟩
  obtain ⟨w,l⟩ := k p y
  rw [if_pos y,Late,← touches,w.decoded_bill]
  have u := packet_strict (unrank_strict A m) l
  rw [rank_high,unrank_end] at u
  exact u.not_ge

theorem read (p : Issuer A f m h) (u : m ∈ pathOf A x) (t : after A f < limit f m h) :
    rankPacket (priceCut A x m).idxOf (bill (fromPrice A K f)) = K f := by
  rw [from_price p,if_pos t]
  exact (k p t).1.decoded_repay (k p t).2.le u
end PriceSource
end
end R5Z.Fee.Pieces
