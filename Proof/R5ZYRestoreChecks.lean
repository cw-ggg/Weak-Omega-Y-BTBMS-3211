import R5ZYRestore
import R5ZStrongSeed

/-! 无界种子族与原始表的分支回归。 -/
set_option autoImplicit false
namespace R5Z.YRestore
open Letter.SupportY
open CrownThin (input)

theorem seed_readback (j : ℕ) : read? (LetterRun.entry [1,j+3]) = some [1,j+3] :=
  by
    have h := readback_checked (StrongRun.seed_epsilon j)
    rw [show (OmegaY.PTO.root (j+1)).val.val = [1,j+3] from rfl] at h
    exact h

#guard anchorY [4] == [1,2]
#guard anchorY [4,5] == [1,2,4]
#guard anchorY [4,9,5] == [1,2,5,4]
#guard bad (input [1,2,4,6]) 3 == 2
#guard bad (input [1,2,4,7]) 3 == 2
#guard bad (input [1,2,4,8]) 3 == 0
#guard marked (input [1,2,4,9,15]) 4 2 && bad (input [1,2,4,9,15]) 4 == 3
#guard anchorY [4,9,15] == [1,2,5,9]
#guard anchorY [4,8,9,12] == [1,2,4,5,8]
#guard scan [4,8,9,12] == [(8,[12])]
#guard support [4,8,9,12] == [1,2,5]
#guard support [4,9,5] == [1,2,5]
#guard support [4,5] == [1,2]
#guard joinLetters [] == [1,2]
#guard joinLetters [[4,9],[4,9]] == [1,2,5,4,9]
#guard read? [[4,9],[4,9]] == some [1,3,2,5,4,9]
#guard read? [[4,9],[4,8,9,12]] == some [1,3,2,5,4,8,9,12]
#guard read? [[4,8,9,12]] == none
#guard read? [[4],[4,9]] == none
#guard read? [] == none
#guard read? [[]] == none
#guard read? [[4]] == some [1,2,4]
#guard read? [[4,9]] == some [1,3]
#guard !epsilon [1,3,4,2,5,4,9]
#guard [[1,3],[1,3,4],[1,3,2,5,4,9],[1,2,4,5]].all fun w => read? (LetterRun.entry w) == some w
#eval [[4,5],[4,6],[4,9,15],[4,8,9,12]].map fun d => (d,anchorY d,scan d,support d)
#eval [[],[[4,8,9,12]],[[4,9],[4,8,9,12]],[[4,9],[4,9]],[[4],[4,9]]].map fun b =>
  (b,joinLetters b,restoreY b,check b,read? b)

end R5Z.YRestore
