import R5ZRenameYFull
set_option maxHeartbeats 3500000
namespace R5ZRenameYFull.Checks
open R5Z R5Z.Letter R5Z.Cantor.Codec R5ZZoneYRun R5ZRenameYFull
#guard YRestore.check [[4,9],[4,8,9,12,8,9,11]]
#guard YRestore.check [[4,8,9,11,11,8,9,11]]
#guard YRestore.check [[4,9],[4,8,9,12,8,9,12,8,9,11]]
#guard YRestore.check [[4,8,9,11,11,8,9,11,11,8,9,11]]
#guard YRestore.check [[4,8,9,11,8,9,11,11]] == false
#guard names [4,8,9,12,8,9,12,8,9,11] == [[1,3],[1,3],[1,2,4]]
#guard compress [4,8,9,12,8,9,12,8,9,11] == some [4,8,9,11,11,8,9,11,11,8,9,11]
#guard rename (words.high [[1,2,4],[1,3]]) [4,8,9,11,11,8,9,11,11,8,9,11] == some [4,8,9,12,8,9,12,8,9,11]
#guard YRestore.check [[4,8,9,12,8,9,12,8,9,11]] == false

/-- 只从原生反读成功出发，允许同一实头有任意多片。 -/
theorem from_checked {ds : Blocks} {w x : Word} (h : YRestore.read? ds = some x) (a : w ∈ ds) :
    ∃ t, compress (treeHead w) = some t ∧ RealHead t ∧ R5ZYZone.Strict [t] ∧ Admissible [t] := by
  obtain ⟨_,e,b,_,c,d,_⟩ := compressed_real (checked_head h a).1
  exact ⟨_,e,b,c,d⟩
end R5ZRenameYFull.Checks
