import R5ZCantorLiftFrontierDiagnostic
import R5ZSelfTermChecks
/-! The general probe on two actual ports. Its index counts the budget used
for the child requests, excluding the one final parent step. -/
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 26000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Example
open R5ZSelfTerm (YMachine BMachine innerB callsY)
open R5ZTipDepth (inner limit stable grow eval)
open R5ZSelfReadY (original w)
open R5ZSelfPassBT (H)
open R5ZStableScanY (sample test_head)
open Weak (Word)
open BTBMS (Forest)

abbrev fromY := probe yRun bRun YMachine
abbrev fromB := probe bRun yRun BMachine

theorem childrenY (n : ℕ) (x : Word) : ready yRun bRun YMachine (n+1) x = true := by
  refine ready_iff.mpr ?_
  intro z i
  rw [callsY i]
  exact ⟨R5ZRenameBT.least,grow (n:=1) (Nat.succ_le_succ (Nat.zero_le n)) rfl⟩

theorem childrenB (n : ℕ) (x : Forest) : ready bRun yRun BMachine n x = true := by
  simp [ready,innerB]

theorem finalY (n : ℕ) {x : Word} (s : yRun.stable x = true) :
    fromY (n+1) x = some (limit yRun bRun YMachine x) :=
  (verdict s).mpr ⟨childrenY n x,rfl⟩

theorem finalB (n : ℕ) {x : Forest} (s : bRun.stable x = true) :
    fromB n x = some (limit bRun yRun BMachine x) :=
  (verdict s).mpr ⟨childrenB n x,rfl⟩

theorem example_pair (n : ℕ) : fromY n w = some (some H) ∧ fromB n H = some (some w) := by
  let r := R5ZTipDepth.run yRun bRun YMachine n
  let t := R5ZTipDepth.run bRun yRun BMachine n
  obtain ⟨a,b⟩ := Self.crossing r t
  have s : yRun.stable w = true := Self.source.stable
  have u := Self.target.stable
  refine ⟨(probe_yes s).mpr ?_,(probe_yes u).mpr ?_⟩
  · change yRun.step bRun (R5ZTipDepth.resolve yRun bRun YMachine r) r w = some H
    rw [step,if_pos s,a];simp [u]
  change bRun.step yRun (R5ZTipDepth.resolve bRun yRun BMachine t) t H = some w
  rw [step,if_pos u,b];simp [s]

theorem example_even : fromY 0 sample = none ∧ ∀ n, fromY (n+1) sample = some none := by
  have s : yRun.stable sample = true := test_head.2
  have c : inner YMachine sample = [[4]] := (R5ZTipDepth.stable s).symm.trans R5ZSelfTerm.Checks.nested.2
  constructor
  · rw [fromY,probe,ready,c];rfl
  intro n
  rw [finalY n s]
  exact (R5ZTowerTerm.covered (D:=bRun) (R5ZSelfTerm.stableY sample s)).symm.trans
    R5ZSelfTerm.Checks.rejected

theorem sharp : (∃ x, yRun.stable x = true ∧ fromY 0 x = none) ∧
    ∀ x, yRun.stable x = true → fromY 1 x ≠ none := by
  refine ⟨⟨sample,test_head.2,example_even.1⟩,fun x s => ?_⟩
  rw [finalY 0 s];simp
end R5Z.Cantor.Queries.LiftRun.Frontier.Example
