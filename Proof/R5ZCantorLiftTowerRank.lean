import R5ZCantorLiftTowerSeed
import R5ZHZYMountainJoint
import R5ZHZYPhys
import R5ZHZYCoverUniform
/-! Absolute bounds and a criterion using only an unbounded set of physical branches. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open R5ZFullPairRank (dst target live)
open R5ZYLiftPosition (b point)
open R5TriProbe (R)
open R5ZHZYMountain
open R5ZHZYCover (Screen Data branch)
open OmegaY.PTO (rho)
open R5Translator (EqualRank)
open OneY.PairPTO (seedRank)

theorem window (k : ℕ) :
    rho (R5ZYLiftPosition.weak (k+2)) ≤ R (dst k true) ∧
    R (dst k true) < rho (R5ZYLiftPosition.weak (2*k+62)) := by
  refine ⟨Joint.upper k, (R5ZFullPairRank.ordered true k).2.trans ?_⟩
  rw [show 2*k+62 = 2*(k+1)+60 by omega]
  exact R5HighIntegrate.upper 0 (k+1)

theorem strict (k j : ℕ) : b (k+2) < b (j+2) ↔ target k true < target j true := by
  rw [← R5ZFullPairRank.raw,← R5ZFullPairRank.raw j,← R5TriProbe.compare]
  exact R5ZYLiftPosition.increasing.2.1.lt_iff_lt.trans
    ((Nat.add_lt_add_iff_right (k:=2)).trans (R5ZFullPairRank.inc true).lt_iff_lt.symm)

theorem graph (n k j : ℕ) :
    (toOrdinary (n+1) (b (k+2)) = some (target j true) ↔ k = j) ∧
    (toWeak (n+1) (target j true) = some (b (k+2)) ↔ k = j) := by
  rw [(diagonal n k).1,(diagonal n j).2,Option.some.injEq,Option.some.injEq]
  have inj : Function.Injective (fun i => target i true) := by
    intro i l e
    apply (R5ZFullPairRank.inc true).injective
    have u : dst i true = dst l true := by
      apply Subtype.ext;apply Subtype.ext
      rw [R5ZFullPairRank.raw,R5ZFullPairRank.raw]
      exact e
    exact congrArg R u
  exact ⟨inj.eq_iff,by rw [R5ZYLiftPosition.increasing.2.1.injective.eq_iff,
    Nat.add_right_cancel_iff,eq_comm]⟩

theorem cofinal_test (k : ℕ) : EqualRank (b (k+2)) (target k true) ↔
    ∀ i, ∃ j ≥ i, R5ZFullPairRank.Height.Covered (k+1) (branch k j) := by
  rw [Joint.remaining,← R5ZFullPairRank.Height.reverse (k+1) k true]
  constructor
  · exact fun h i => ⟨i,le_rfl,h i⟩
  intro h i
  obtain ⟨j,le,c⟩ := h i
  rw [R5ZFullPairRank.Height.covered] at c ⊢
  exact lt_of_le_of_lt ((R5PointAnchor.increasing (live k true)).monotone le) c

open scoped R5WCode
structure Check (k i : ℕ) where
  screen : Screen
  sound : ∀ x, BTBMS.IsStd x → R5ZHZYPhys.P (k+1) i x →
    screen.keep (Encodable.encode (R4Validity.enc x))
  supply : screen.Supply (k+2)

def Check.data {k i : ℕ} (c : Check k i) : Data k i where
  screen := c.screen
  P := R5ZHZYPhys.P (k+1) i
  start := (R5ZHZYPhys.slots k i).2
  step := fun h _ e p => R5ZHZYPhys.step h p e
  sound := c.sound
  supply := c.supply

theorem calibrated {k : ℕ} (c : ∀ i, ∃ j ≥ i, Nonempty (Check k j)) (n : ℕ) :
    toOrdinary (n+1) (b (k+2)) = some (target k true) ∧
    toWeak (n+1) (target k true) = some (b (k+2)) ∧ EqualRank (b (k+2)) (target k true) := by
  refine ⟨(diagonal n k).1,(diagonal n k).2,(cofinal_test k).mpr ?_⟩
  intro i
  obtain ⟨j,l,⟨t⟩⟩ := c i
  exact ⟨j,l,R5ZHZYCover.cover t.data⟩
end R5Z.Cantor.Queries.LiftRun.Tower
