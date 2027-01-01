import R5ZFullReadYPacket
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZFullReadY
open R5Z R5ZStableScanY R5ZTipStruct R5ZYLiftPosition
open BTBMS (Forest)

def vacuum : Packet Forest := .mk [] .empty
def delta : Packet Forest := .mk [plain .empty] .empty

def target (p : Bool) : Tree Forest :=
  let v : Packet Forest := .mk [] (if p then one else .empty)
  let t : Tree Forest := .mk (.odd 1 [(1,delta),(1,v)] []) vacuum
  .mk (.odd 0 [(0,delta)] [t]) vacuum

theorem swap (p : Bool) (r : Y → Option Forest) (q : Forest → Option Y) :
    (read (block p.toNat)).bind (resolveTrees yCodec bCodec (go r) (block p.toNat) 7) =
      some ([],[target p]) ∧
    (∀ h, resolveTrees bCodec yCodec (back q) h 7 [target p] = some ([],[tree p])) ∧
    (R5ZTipStruct.scan yCodec.leaves 8).tree (tree p) = [] ∧
    yCodec.headLeaves (block p.toNat) = [] ∧
    (R5ZTipStruct.scan bCodec.leaves 8).tree (target p) = [] := by
  rw [actual]; cases p <;> exact ⟨rfl,fun _ => rfl,rfl,rfl,rfl⟩
end R5ZFullReadY
