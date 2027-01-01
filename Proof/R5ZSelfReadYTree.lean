import R5ZSelfReadYRows
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace R5ZSelfReadY
open R5ZTipStruct R5ZStableScanY
open BTBMS (Forest)

/-- 头号为 1,3,3,5。两枚 3 号之间是低接，另两处为严格高孩子。 -/
def shape {X : Type} (zero unit : X) : Tree X :=
  let e : Packet X := .mk [] zero
  let d : Packet X := .mk [plain zero] zero
  let u : Packet X := .mk [] unit
  let last : Tree X := .mk (.odd 2 [(2,d),(2,u),(2,e)] []) e
  let lower : Tree X := .mk (.odd 1 [(1,d),(1,u)] [last]) e
  let upper : Tree X := .mk (.odd 1 [(1,d),(1,u)] []) (.mk [lower] zero)
  .mk (.odd 0 [(0,d)] [upper]) e

def tree : YTree := shape [] [1]
def forestY := [tree]
def target : Tree Forest := shape .empty R5ZStableScanY.one
def forestB := [target]

theorem swap (r : Y → Option Forest) (q : Forest → Option Y) :
    resolveTrees yCodec bCodec (go r) w 11 forestY = some ([],forestB) ∧
    (∀ h, resolveTrees bCodec yCodec (back q) h 11 forestB = some ([],forestY)) ∧
    (R5ZTipStruct.scan yCodec.leaves 12).tree tree = [] ∧
    yCodec.headLeaves w = [] ∧ (R5ZTipStruct.scan bCodec.leaves 12).tree target = [] :=
  ⟨rfl,fun _ => rfl,rfl,rfl,rfl⟩
end R5ZSelfReadY
