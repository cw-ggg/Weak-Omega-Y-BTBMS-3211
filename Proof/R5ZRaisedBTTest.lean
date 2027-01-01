import R5ZRaisedBT
/-! 运算检查，含附高中的高名、空词、不同的反读书册与双块。 -/
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT.Test
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZTreeBT (depth book raiseHead)

def first : Forest := .node [doubleRoot]
def double : Forest := .node [doubleRoot,twice 1]
def repeated : Forest := .node [doubleRoot,twice 1,twice 1]
def outerKid : Forest := .node [doubleRoot,twice 1,pair 2]
def innerKid : Forest := .node [doubleRoot,[(1,.node [pair 2])]]
def simple : Forest := .node [doubleRoot,[(1,.node [bare 2])]]
def staysHigh : Forest := .node [doubleRoot,[(1,.node [twice 2])]]
def bad : Forest := .node [doubleRoot,bare 1]

#guard encode first == some []
#guard encode double == some [first]
#guard encode repeated == some [first,first]
#guard encode bad == none
#guard encode staysHigh == some [staysHigh]
#guard encode simple == some [simple]
#guard encode outerKid == some [.node [doubleRoot,bare 1,twice 2]]
#guard (book innerKid).high == [first]
#guard (book outerKid).high == [first]
#guard (encode outerKid).bind (decode (depth outerKid) (book outerKid)) == some outerKid
#guard (encode innerKid).bind (decode (depth innerKid) (book innerKid)) == some innerKid
#guard (encode innerKid).bind (decode (depth innerKid) (book double)) == none
#guard (encode innerKid).bind (decode (depth innerKid+1) (book innerKid)) == none
#guard (joint outerKid innerKid).any fun p => decide (scanLetters p.1 < scanLetters p.2)
#guard (joint first innerKid).any fun p => decide (scanLetters p.1 < scanLetters p.2)
#guard (encode repeated).bind (decode (depth repeated) (book repeated)) == some repeated

/-- 附高充价后的实际单字。 -/
def target : Forest := .node [doubleRoot,[(1,.node [bare 2,twice 3])]]
#guard encode innerKid == some [target]
#guard isHead target
#guard encode target == some [target]
#guard R5ZTreeBT.head target == target
#guard (raiseHead innerKid).map mu == some 5

theorem lengths : mu innerKid = 5 ∧ mu target = 6 ∧ weight innerKid = 10 ∧ weight target = 12 := by
  decide +kernel
end R5ZRaisedBT.Test
