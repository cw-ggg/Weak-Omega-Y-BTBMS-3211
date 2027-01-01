import R5ZFeeBoundaryPublic
/-! 消去辅助价表，得到实际试写的两份原始公用收费。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u x i j q d n y L : ℕ} {h g H : Addr}

local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B
local notation "K" => spliceCost A B q d
local notation "J" => cost (right q d) B
variable (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (r : Anchors B) (k : Returns B) (e : publicRow ≤ g) (a : A.n = q+d+1)
    (sm : records B (q+d) ≤ records A (q+d))
include w o s c r k e a sm

theorem usable : Safe A q K (quoteBody A D) := by
  constructor
  · intro x l u
    exact (below_shift w.slide l (by omega)).mp (w.site l (by omega))
  intro f m h y t z use
  have pa := (registered s o y).mpr z
  rw [spliceCost]
  split
  next l =>
    have b := use.resolve_left (not_le.mpr (y.direct.1.left.trans_le l))
    have pb := (w.same (l.trans_lt w.last.earlier)).mp pa
    have y0 := issuer_before w.same (l.trans_lt w.last.earlier) y
    rw [cost,if_pos pb,quoteBody,quoteBody,quote_at y,quote_at y0,prior w o s c r k sm y t l z b e]
  rw [cost,if_pos pa]

omit w o s c r k e a sm in
theorem actual_cost (i : ℕ) (z : B publicRow 2 i) : J i = quoteBody B E i := by
  rw [cost,if_pos z]

omit w o s c r k e a sm in
structure PublicTrial (A B : Table) (q d : ℕ) : Prop where
  positions : publicSites (fees (right q d) B) B (q+d) (priceStop B) =
    (publicSites (fees (left q d) A) A q (priceStop A)).map (· + d)
  move : ∀ ⦃x⦄, q < x → x ≤ q+d → A publicRow 2 x → ∀ b,
    MovesAt q d (PacketMap.packet q d) (published (fees (left q d) A) A (priceStop A) b x)
      (published (fees (right q d) B) B (priceStop B) (b.map (push q d)) (x+d))
  byRank : ∀ ⦃x⦄, q < x → x ≤ q+d → A publicRow 2 x →
    rankedFees (fees (right q d) B) B (priceStop B) (x+d) =
      (rankedFees (fees (left q d) A) A (priceStop A) x).map (renumber (positionOf A q) (gapWidth A B q d x))
  direct : directHeads (fees (right q d) B) B (q+d) (priceStop B) =
    (directHeads (fees (left q d) A) A q (priceStop A)).map (headMove (positionOf A q) (pathGap B q d).length)
  allHeads : (publicSites (fees (right q d) B) B (q+d) (priceStop B)).map
      (publicHead (fees (right q d) B) B (priceStop B)) =
    (publicSites (fees (left q d) A) A q (priceStop A)).map (fun x =>
      headMove (positionOf A q) (gapWidth A B q d x) (publicHead (fees (left q d) A) A (priceStop A) x))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
