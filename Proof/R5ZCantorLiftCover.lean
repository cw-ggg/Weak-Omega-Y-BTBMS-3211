import R5ZCantorLiftClimb
/-! The exact data of a promoted word, before testing any high-head inequalities.
    Low labels precede high labels. The old names themselves need not be dense. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books SmallTails)

structure Cover {α : Type} [LinearOrder α] (A : LiftRun α) (N : Names α)
    (S H : α → Prop) (b : Books α α) (w : List α) : Prop where
  old : Table.Valid N.score b.old
  high : b.high.Pairwise (· < ·)
  real : ∀ h ∈ b.high, H h
  supply : ∀ d ∈ w, S d
  desc : w.Pairwise (fun d e => e ≤ d)
  full : ∀ z, z ∈ w.flatMap A.site.q.support ↔
    ∃ i < b.old.length + b.high.length, z = A.site.c.tag i

def Lands {α : Type} (A : LiftRun α) (H : α → Prop) (b : Books α α) (w : List α) :=
  ∃ x, H x ∧ A.raise x = some (b,w)

abbrev CoverY := yRun.Cover Y R5ZYFirst.Native R5ZZoneYRun.RealHead
abbrev CoverB := bRun.Cover B R5ZSupportBT.Supplied R5ZZoneBTRun.RealHead
abbrev LandsY := yRun.Lands R5ZZoneYRun.RealHead
abbrev LandsB := bRun.Lands R5ZZoneBTRun.RealHead
end R5Z.Cantor.Queries.LiftRun
