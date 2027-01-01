import R5ZTermGeneral
import R5ZEvenTermInitial

namespace R5ZTermGeneral.Checks
open R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Queries.LiftRun.Even (bPort letter)
open R5ZEvenFamily (readMany)
open R5ZEvenTerm (initialY initialB)
open R5ZEvenBT (head)

abbrev p := Even.yPort readMany

/-- 此族稳定头在两个实际端口上都成功，包含任意多次内调。 -/
theorem family (k : ℕ) :
    resolveY p bPort initialY (letter k) = some (head k) ∧
    resolveB p bPort initialB (head k) = some (letter k) := by
  obtain ⟨a,b,_⟩ := (Even.all k).heads 0
  exact ⟨(resolveY_some initialY).mpr ⟨(Even.all k).native.fin,2,a⟩,
    (resolveB_some initialB).mpr ⟨R5ZEvenBT.ready k,2,b⟩⟩

/-- info: (true, some [4, 8, 13]) -/
#guard_msgs in
#eval (decide (resolveY p bPort initialY (letter 1) = some (head 1)),
  resolveB p bPort initialB (head 1))

/-- info: (some 6, some (some 6, some [4, 7, 11, 16, 22, 29])) -/
#guard_msgs in
#eval let x := [4,7,11,16,22,29]
      (depthY p bPort initialY x, (resolveY p bPort initialY x).map fun y =>
        (depthB p bPort initialB y, resolveB p bPort initialB y))

/-- info: (some 2, true, some 1, none) -/
#guard_msgs in
#eval (depthY Self.yPort Self.bPort R5ZSelfTerm.initialY (letter 1),
  (resolveY Self.yPort Self.bPort R5ZSelfTerm.initialY (letter 1)).isNone,
  depthB Self.yPort Self.bPort R5ZSelfTerm.initialB (head 1),
  resolveB Self.yPort Self.bPort R5ZSelfTerm.initialB (head 1))

/-- info: (none, none) -/
#guard_msgs in
#eval (depthY p bPort initialY [], depthB p bPort initialB .empty)

end R5ZTermGeneral.Checks
