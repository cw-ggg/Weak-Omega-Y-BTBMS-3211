import R5ZFullBTPairPass
set_option autoImplicit false
namespace R5ZSelfPassBT
open BTBMS R5ZFullBTPair R5ZStableBT

/-- 每件价有自己的附高。第三件裸付同父。 -/
abbrev pay (x : ℕ) : Column := row x 0 true ++ [(x,Tree.empty)]
abbrev transfer : Column := [(2,Tree.empty),(1,pureH 3 0),(1,lastH 3 true)]
abbrev B₀ : Forest := .node [[],pay 0]
abbrev B₁ : Forest := .node [[],firstRow 0,pay 1]
abbrev U : Forest := .node [[],firstRow 0,row 1 0 true,pay 2]
abbrev T : Forest := .node [[],firstRow 0,row 1 0 true,transfer,pay 3]
abbrev H : Forest := encodeHead B₀
end R5ZSelfPassBT
