import R5ZStableBTBudget
import R5ZStableBTPhysical
import R5ZRaiseDescBTTest

/-! 有空档的实头，单头压名后与共同压名不同。 -/
set_option maxHeartbeats 2200000
namespace R5ZStableBT.Test
open BTBMS R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZRaisedBT
open R5ZRaisedBT.Test R5ZRaiseDescBT.Example
open R5Z.Cantor.Codec (forests)

#guard !stable R5ZRaisedBT.Test.first
#guard !stable double
#guard !stable innerKid
#guard !stable lastFix
#guard isHead spare
#guard stable spare
#guard stable target
#guard stable staysHigh
#guard budget lastFix == 9
#guard budget innerKid == 8
#guard budget spare == 6
#guard budget target == 6
#guard lower spare == some target
#guard encode spare == some [target]
#guard encode spare != some [spare]
#guard forests.width (supportLeaves spare) == some 2
#guard forests.width (supportLeaves target) == some 1
#guard (joint spare target).map (fun p => (scanLetters p.1,scanLetters p.2)) == some ([spare],[target])
#guard scanLetters (decodeHead spare) == [spare]
#guard encodeHead (decodeHead spare) == spare
#guard decodeHead spare != decodeHead target
#guard R5ZPaste.check (decodeHead spare)

theorem actual_gap : stable spare = true ∧ stable target = true ∧ spare ≠ target ∧
    budget spare = budget target ∧ budget innerKid < budget lastFix := by decide +kernel

theorem sparse_leaf : R5ZRenameBT.FiniteLeaves spare := by
  intro a m
  have q : R5ZBTZone.atoms spare = [R5ZFan.finite 1] := by decide +kernel
  rw [q] at m
  exact ⟨1,List.mem_singleton.mp m⟩

theorem compressed_only : lower spare = some target ∧ encode spare ≠ some [spare] := by
  have l : lower spare = some target := by decide +kernel
  refine ⟨l,fun g => ?_⟩
  have t := ((literal_iff (encode_iff.mp g).1).mp g).2
  exact actual_gap.2.2.1 (Option.some.inj (t.symm.trans l))

end R5ZStableBT.Test
