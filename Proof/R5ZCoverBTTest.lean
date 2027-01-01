import R5ZCoverBT
import R5ZRaiseImageBTTest

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
namespace R5ZCoverBT.Test
open R5Z.Cantor.Queries.LiftRun
open R5ZRaisedBT.Test (innerKid target)
open R5ZRaiseDescBT.Example (spare)
open R5ZTreeBT (book)

/-- 空词既无低名也无高名。 -/
theorem empty_iff (b : BBook) : CoverB b [] ↔ b = ⟨[],[]⟩ := by
  rw [cover_iff]
  constructor
  · intro u;exact R5ZRaiseImageBT.Test.unused u rfl
  intro e
  exact ((R5ZRaiseImageBT.image_iff b []).mp ((R5ZRaiseImageBT.Test.empty_iff b).mpr e)).1

/- 同一词分别经高册和带间隙的旧册升降。 -/
#guard (book innerKid).high != (book spare).high
#guard (bRun.raise innerKid).any fun p => p.1.high == (book innerKid).high && p.1.old == (book innerKid).old && p.2 == [target]
#guard (bRun.raise spare).any fun p => p.1.high == (book spare).high && p.1.old == (book spare).old && p.2 == [target]
#guard bRun.lower (book innerKid) [target] == some innerKid
#guard bRun.lower (book spare) [target] == some spare

end R5ZCoverBT.Test
