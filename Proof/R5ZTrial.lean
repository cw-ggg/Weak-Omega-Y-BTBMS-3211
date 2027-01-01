import R5ZDelta
import R5ZBTGate
/-! 试写的三列例。末列在额度已经到达下端后，仍向有效父付一裸。 -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
namespace R5Z.Guard.Trial
open BTBMS

def low : Key := BT.floorFee 0 0
def high : Key := BT.pureFee 1
def start : BT.Row Key := [(2,low)]
def last : Fee Key := fee 1 Tree.empty

def gate : Gate Key where
  initial := []
  lo := low
  hi := high
  active _ i := decide (i = 1)
  regular := by simp [Scan.Noninc]

def oldTest (c : BT.Row Key) (u : Fee Key) : Bool :=
  gate.active c (ofLex u).1 && decide ([low] ≤ BT.amount (c ++ [ofLex u]) ∧
    BT.amount (c ++ [ofLex u]) ≤ [high])

def oldResult : Fees Key := if oldTest start last then [gate.down last] else [last]

theorem counter : BT.amount start = [low] ∧ oldTest start last = true ∧
    [last] < oldResult ∧ gate.test start last = false ∧ gate.row start [last] = [last] := by
  decide +kernel

def firstCol : Column := [(0,.node (List.replicate 2 [(1,.empty),(1,.empty)]))]
def secondCol : Column := List.replicate 3 (1,.empty)
def thirdCol : Column := [(2,.node [[(3,.empty),(0,.empty)]]),(1,.empty)]

theorem native : BT.g (BT.priceRow 1 firstCol) [high] = some 0 ∧
    BT.g (BT.priceRow 2 secondCol) [high] = none ∧
    BT.priceRow 3 thirdCol = start ++ [ofLex last] ∧
    BT.g (BT.priceRow 2 secondCol) [low] = none ∧
    gate.row [] [fee 2 low,last] = [fee 2 low,last] := by
  decide +kernel

end R5Z.Guard.Trial
