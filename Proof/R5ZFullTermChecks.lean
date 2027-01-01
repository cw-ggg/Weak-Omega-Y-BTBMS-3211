import R5ZFullTerm
namespace R5ZFullTerm.Checks
open R5ZTipDepth R5ZHeadWF R5Z.Cantor.Queries
open LiftRun (yRun bRun)
open R5ZStableScanY (sample branch test_head actual)
set_option maxHeartbeats 4500000
set_option maxRecDepth 21000

theorem read : YMachine.read sample = some [branch] := by
    change (R5ZStableScanY.read sample <|> _) = _
    rw [actual]; rfl

theorem fuel : YMachine.fuel sample [branch] = 5 := by
    change (if (R5ZStableScanY.read sample).isSome then 5 else 7) = 5
    rw [actual]; rfl

theorem nested : yFace.Fin sample ∧ children yRun YMachine sample = [[4]] := by
  refine ⟨test_head.1,?_⟩
  rw [stable (show yRun.stable sample = true from test_head.2),inner]
  rw [read]
  simp only [fuel]
  rfl

theorem short : eval yRun bRun YMachine 1 sample = none := by
  have h : enough yRun YMachine 1 sample ≠ true := fun e => by
    have a := enough_succ.mp e
    rw [nested.2] at a
    have u := a [4] List.mem_cons_self
    contradiction
  rw [eval,if_neg h]

theorem accepted : eval yRun bRun YMachine 1 [4] = some (some R5ZRenameBT.least) := by
  rw [eval,if_pos (by rfl)]
  rfl

theorem rejected : eval yRun bRun YMachine 2 sample = some none := by
  have h : yRun.stable sample = true := test_head.2
  rw [eval,if_pos (stableY sample h)]
  change some (step yRun bRun YMachine (run yRun bRun YMachine 1) sample) = some none
  rw [step,LiftRun.step,if_pos h,R5ZTipDepth.resolve]
  rw [read,Option.bind_some,fuel]
  rfl
end R5ZFullTerm.Checks
