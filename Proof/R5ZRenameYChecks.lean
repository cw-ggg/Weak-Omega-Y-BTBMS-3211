import R5ZRenameY
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRenameY.Checks
open R5Z R5Z.Letter R5Z.Cantor.Codec R5ZZoneYRun

#guard names [4,8,9,12,8] == [[1,3]]
#guard compress [4,8,9,12,8] == some [4,8,9,11,8]
#guard rename (words.high [[1,3]]) [4,8,9,11,8] == some [4,8,9,12,8]
#guard names [4,8,9,12,8,9,11] == [[1,3],[1,2,4]]
#guard joint [4,8,9,12] [4,8,9,11] == [[1,2,4],[1,3]]
#guard compress [4,8,9,12] == compress [4,8,9,11]
#guard compressAll [[4,8,9,12],[4,8,9,11]] == some [[4,8,9,11,11],[4,8,9,11]]
#guard compressAll [[4,8,9,12,8,9,11]] == some [[4,8,9,11,11,8,9,11]]
#guard YRestore.read? [[4,9],[4,8,9,12,8]] != none
#guard YRestore.read? [[4,8,9,11,8]] != none

/-- 原生检查成功时，非末片压名也可回到字母许可。 -/
theorem from_checked {ds : Blocks} {w x : Word} (h : YRestore.read? ds = some x) (a : w ∈ ds)
    (l : (names (treeHead w)).length ≤ 1) : ∃ t, compress (treeHead w) = some t ∧ RealHead t ∧
      R5ZYZone.Strict [t] ∧ Admissible [t] := by
  obtain ⟨_,e,b,_,c,d,_⟩ := compressed_single (checked_head h a).1 l
  exact ⟨_,e,b,c,d⟩

end R5ZRenameY.Checks
