import R5ZZoneYRun
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZZoneYRun.Checks
open R5Z

theorem generated {s : OmegaY.Expansion.Dynamics.Expr} (a : Letter.Epsilon s)
    {w : Letter.Word} (b : w ∈ LetterRun.entry s.val) :
    RealHead (treeHead w) ∧ Cantor.Codec.Native Cantor.Y (names (treeHead w)) := by
  obtain ⟨r,n,_⟩ := checked_head (YRestore.readback_checked a) b
  exact ⟨r,n⟩

#guard YRestore.read? [[4,9],[4,8,9,12]] == some [1,3,2,5,4,8,9,12]
#guard names [4,8,9,12] == [[1,3]]
#guard supportLeaves [4,8,9,12] == [[1,3]]
#guard body (atHead false [4,8,9,12]) == [1,2,4,8,-8]
#guard compress [4,8,9,12] == some [4,8,9,11]
#guard renameMap [([1,2,4],[1,3])] [4,8,9,11] == some [4,8,9,12]
#guard renameMap [([1,2,4],[1,3])] [4,8,9,12] == none
#guard YRestore.read? [[4,7,8,7,8,7]] == some [1,2,4,7,8,7,8,7]
#guard names [4,7,8,7,8,7] == [[1],[1]]
#guard replace [4,7,8,7,8,7] [[],[1,1,1]] == [4,7,7,8,8,8,7]
#guard names [4,7,7,8,8,8,7] == [[1,1,1]]
#guard supportLeaves [4,8,9,11] == [[1,2,4]]
#guard YRestore.read? [[4,7,9,10,9,8,7]] == some [1,2,4,7,9,10,9,8,7]
#guard kids (extractZones [4,7,9,10,9,8,7] true) == [[[4,5],[4]]]
#guard values (extractZones [4,7,9,10,9,8,7] true) == [[1]]
#guard putHead true [4,7,9,10,9,8,7] [[]] == [4,7,9,10,9,7]
#guard values (extractZones [4,7,9,10,9,7] true) == [[]]
#guard kids (extractZones [4,7,9,10,9,7] true) == [[[4,5],[4]]]
#guard [[1,2,4]].all YRestore.epsilon
#guard rename (lookup [[1,3]] [[1,2,4]]) [4,8,9,12] == some [4,8,9,11]
#guard rename (lookup [[1,2,4]] [[1,3]]) [4,8,9,11] == some [4,8,9,12]
#guard dropBase (install (extractZones [4,7,9,10,9,8,7] true)) == [4,7,9,10,9,8,7]
#guard renameMap [] [4,7] == some [4,7]
#guard install (extractZones [4,7,9,10,9,8,7] true) true == [4,7,9,10,9,8,7]
#guard dropBase (install (extractZones (fullHead [4,8,9,12]))) == [4,8,9,12]
#eval ([ [4,8,9,12], [4,7,8,7,8,7], [4,7,9,10,9,8,7] ] : Letter.Blocks).map fun w =>
  (w,body (atHead false w),names w,supportLeaves w,compress w,kids (atHead true w))
end R5ZZoneYRun.Checks
