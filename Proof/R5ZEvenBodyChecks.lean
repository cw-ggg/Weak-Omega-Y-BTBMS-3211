import R5ZEvenBodyTrace
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5ZEvenBody
open BTBMS (Forest)
open R5Z.HistStart.Bare (bar)
open R5Z.PhysBT (forest)
open R5ZStableScanY (Y two)
open R5ZEvenBT (blank)
open R5ZEvenY (extended writeY)

/-- 最深一层不需要额外的回调。 -/
def convertY := runY (R5ZEvenBT.resolveY (fun _ => none))
def convertB := runB (R5ZEvenBT.resolveB (fun _ => none) writeY)

theorem examples (p : Bool) :
    convertY (extended p) = some ([(R5ZEvenY.head p,R5ZEvenBT.head p.toNat)],head p.toNat) ∧
    convertB (head p.toNat) = some ([(R5ZEvenBT.head p.toNat,R5ZEvenY.head p)],extended p) :=
  actual_swap p _ _

#guard convertY [4,8,13,20] == some ([([4,8],R5ZEvenBT.head 0)],head 0)
#guard convertY [4,8,13,20,28] == some ([([4,8,13],R5ZEvenBT.head 1)],head 1)
#guard convertB (head 0) == some ([(R5ZEvenBT.head 0,[4,8])],[4,8,13,20])
#guard convertB (head 1) == some ([(R5ZEvenBT.head 1,[4,8,13])],[4,8,13,20,28])
#guard (runB (fun _ => none) (head 1)).isNone
#guard (runY (fun _ => none) [4,8,13,20]).isNone
#guard (read (head 0)).bind write == some (head 0)
#guard (read (head 1)).bind write == some (head 1)
#guard (read (head 64)).bind write == some (head 64)
#guard (read (R5ZEvenBT.head 1)).isNone
#guard (readBT (forest [[],bar 0 3,bar 1 2,bar 2 1])).isNone
#guard (readBT (forest [[],bar 0 3,bar 1 2,[(2,.empty),(1,.empty)]])).isNone
#guard (readBT (forest [[],bar 0 3,bar 1 2,bar 2 3,bar 2 2])).isNone
#guard (write [.mk (.odd 0 [(0,blank)] [.mk (.even two (skeleton 1) [blank]) blank]) blank]).isNone
#guard (write (R5ZEvenBT.trees 1)).isNone
#guard (putCore 1 2 (forest [[],[],bar 1 3])).isNone
end R5ZEvenBody
