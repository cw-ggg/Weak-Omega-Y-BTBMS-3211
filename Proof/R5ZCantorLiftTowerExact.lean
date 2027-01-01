import R5ZCantorLiftTowerEquality
import R5ZCantorLiftSelfRun
/-! The native rank graph on the complete sequence of weak children of (1,4). -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open R5ZFullPairRank (dst target eq_iff)
open R5TriProbe (R child)
open R5Translator (EqualRank)
open R5ZYLiftPosition (b)
open OmegaY.PTO (rho)
open R5ZTowerTerm (decideY decideBT)
open OneY.PairPTO (seedRank)

theorem rank_all (i : ℕ) : rho (R5ZYLiftPosition.weak i) = R (image i) := by
  match i with
  | 0 => exact initial.1
  | 1 => exact initial.2
  | k+2 =>
    exact (eq_iff (s:=R5ZYLiftPosition.weak (k+2)) rfl (image_word (k+2))).mp
      (R5ZTowerChallenge.equality k)

theorem equal_all (i : ℕ) : EqualRank (b i) (output i) :=
  ⟨R5ZYLiftPosition.weak i,image i,rfl,image_word i,rank_all i⟩

theorem integers (k : ℕ) : seedRank (k+3) = R (dst k true) :=
  (R5ZFullPairRank.Height.diagonal_iff k true).mp (R5ZTowerChallenge.equality k)

theorem covered_all (k j : ℕ) : R5ZFullPairRank.Height.Covered (k+1) (R5ZHZYCover.branch k j) :=
  ((R5ZFullPairRank.Height.pair_test k).mp (R5ZTowerChallenge.equality k)).2 j

theorem ten : EqualRank [1,3,10] (target 0 true) := by
  rw [←R5ZYLiftPosition.second.2];exact R5ZTowerChallenge.equality 0

theorem native_cuts (i j : ℕ) :
    (rho (R5ZYLiftPosition.weak i) < R (child 1 j) ↔ i ≤ j+1) ∧
    (R (child 1 j) < rho (R5ZYLiftPosition.weak i) ↔ j+2 ≤ i) := by
  rw [rank_all];exact cuts i j

/-- Both endpoints vary freely on the opposite side. -/
theorem exact_graph (i n : ℕ) (x : Weak.Word) (t : BTBMS.Forest) :
    ((toOrdinary (n+1) (b i) = some t ↔ EqualRank (b i) t) ∧
      (toWeak (n+1) (output i) = some x ↔ EqualRank x (output i))) ∧
    ((decideY (b i) = some t ↔ EqualRank (b i) t) ∧
      (decideBT (output i) = some x ↔ EqualRank x (output i))) ∧
    ((Self.toOrdinary (n+1) (b i) = some t ↔ EqualRank (b i) t) ∧
      (Self.toWeak (n+1) (output i) = some x ↔ EqualRank x (output i))) := by
  have e := equal_all i
  have f : output i = t ↔ EqualRank (b i) t := ⟨fun h => h ▸ e,fun h => (e.identify h).mp rfl⟩
  have g : b i = x ↔ EqualRank x (output i) := ⟨fun h => h ▸ e,fun h => (e.identify h).mpr rfl⟩
  simp only [(all n i).1,(all n i).2,(decided i).1,(decided i).2,
    (Self.children n i).1,(Self.children n i).2,Option.some.injEq,f,g,and_self]
end R5Z.Cantor.Queries.LiftRun.Tower
