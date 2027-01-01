import R5ZFullTowerPacketStack
import R5ZFullBTPair

set_option autoImplicit false
namespace R5ZSelfPacketBT
open BTBMS R5Z.HistStart.Bare
open R5Z.PhysBT (forest)
open R5ZStableScanY (plain one Y)

def D (z : ℕ) : Forest := forest [bar z 2]
def I (z : ℕ) : Forest := forest [bar z 1]

def table : Forest := forest [[], [(0,D 1)], [(1,D 2),(1,I 2)],
  [(2,Tree.empty),(1,D 3),(1,I 3)], [(3,D 4),(3,I 4),(3,Tree.empty)]]

/-- 同一个名次出现两次，中间是低边。末笔裸价保留为空包。 -/
def shape {X : Type} (x v : X) : List (R5ZTipStruct.Tree X) :=
  let e := R5ZTipStruct.Packet.mk [] x
  let d := R5ZTipStruct.Packet.mk [plain x] x
  let i := R5ZTipStruct.Packet.mk [] v
  let a := R5ZTipStruct.Tree.mk (.odd 2 [(2,d),(2,i),(2,e)] []) e
  let b := R5ZTipStruct.Tree.mk (.odd 1 [(1,d),(1,i)] [a]) e
  let c := R5ZTipStruct.Tree.mk (.odd 1 [(1,d),(1,i)] []) (.mk [b] x)
  [.mk (.odd 0 [(0,d)] [c]) e]

def trees := shape Tree.empty one
def weakTrees := shape ([] : Y) [1]

end R5ZSelfPacketBT
