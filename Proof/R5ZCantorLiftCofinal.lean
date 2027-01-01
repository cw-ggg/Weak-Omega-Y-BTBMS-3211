import R5ZCantorLiftLine
/-! A uniform budget at the first stable branch for every two-entry seed,
    and two such branches at arbitrary heights in the four-entry family. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Queries.LiftRun.Line
open Heads (Forward Backward fromY fromBT)
open Weak (Word)
open BTBMS (Forest)
open R5TriProbe (L R node)
open R5ZStableScanY (line)
open R5ZStableSeeds (headB)
open R5Translator (EqualRank)

def readY : Forward := R5ZTipDepth.resolve yRun bRun towardB (forward 0)
def readB : Backward := R5ZTipDepth.resolve bRun yRun towardY (backward 0)
def ordinaryOf := fromY (toB readY)
def weakOf := fromBT (toB readY) (toY readB)

theorem seed (k : ℕ) :
    ordinaryOf [1,k+3] = some (L k) ∧ weakOf (L k) = some [1,k+3] ∧ EqualRank [1,k+3] (L k) :=
  R5ZStableSeeds.outer (send (forward 0) k) (receive (backward 0) k)

theorem cofinal {a : Ordinal.{0}} (l : a < OmegaY.PTO.omegaType) :
    ∃ k, a < R (node k) ∧ R (node k) < OmegaY.PTO.omegaType ∧
      ordinaryOf [1,k+3] = some (L k) ∧ weakOf (L k) = some [1,k+3] ∧ EqualRank [1,k+3] (L k) := by
  obtain ⟨k,b,c,_⟩ := R5ZStableSeeds.cofinal l
  exact ⟨k,b,c,seed k⟩

theorem pair {k j : ℕ} (l : j ≤ k) :
    ordinaryOf [1,k+3,2,j+5] = some (Pairs.display k j) ∧
    weakOf (Pairs.display k j) = some [1,k+3,2,j+5] ∧
    EqualRank [1,k+3,2,j+5] (Pairs.display k j) :=
  R5ZStableSeeds.four_outer l (send (forward 0) k) (receive (backward 0) k)
    (send (forward 0) j) (receive (backward 0) j)

theorem exact_pair (k j : ℕ) (d : Forest) :
    (ordinaryOf [1,k+3,2,j+5] = some d ↔ j ≤ k ∧ d = Pairs.display k j) ∧
    (weakOf d = some [1,k+3,2,j+5] ↔ j ≤ k ∧ d = Pairs.display k j) := by
  have p : ordinaryOf [1,k+3,2,j+5] = some d ↔ j ≤ k ∧ d = Pairs.display k j := by
    constructor
    · intro e
      have v := e
      unfold ordinaryOf fromY checkY at v
      split at v
      · next a =>
        have l := Pairs.exact_window.mp ((Weak.valid_iff _).mp a)
        exact ⟨l,Option.some.inj (e.symm.trans (pair l).1)⟩
      contradiction
    rintro ⟨l,rfl⟩;exact (pair l).1
  refine ⟨p,fun e => p.mp (checked.mp e).2,?_⟩
  rintro ⟨l,rfl⟩;exact (pair l).2.1
end R5Z.Cantor.Queries.LiftRun.Line
