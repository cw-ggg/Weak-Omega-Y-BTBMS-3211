import R5ZFullTowerBT
set_option autoImplicit false
namespace R5ZFullTowerBT
open BTBMS R5ZFullPairRank

/-- n=2 一致。n>2 时，冠数已超过双层族。 -/
theorem overlap : table 0 = R5ZFullBTPair.table 0 true ∧
    target 0 true = R5ZFullBTPair.original 0 true := ⟨rfl,rfl⟩

theorem distinct (k j : ℕ) (p : Bool) : table (k+1) ≠ R5ZFullBTPair.table j p := by
  intro e
  have d := congrArg (fun F : Forest => F.cols.length) e
  simp only [table,Tree.cols,List.length_cons,rows_len,List.length_nil] at d
  omega

#guard inflate (target 0 true) == some (table 0)
#guard inflate (target 1 true) == some (table 1)
#guard deflate (table 1) == some (target 1 true)
#guard inflate (target 9 true) == some (table 9)
#guard deflate (table 9) == some (target 9 true)
#guard inflateHead (headB 6 true) == some (table 6)
#guard deflateHead (table 6) == some (headB 6 true)
#guard inflate (target 1 false) == none
#guard inflate (R5ZFullBTPair.original 1 true) == none
#guard deflate (R5ZFullBTPair.table 1 true) == none
#guard inflateHead (target 1 true) == none
#guard deflate (.node [[],cap 0,cap 1,row 1 1 true]) == none
end R5ZFullTowerBT
