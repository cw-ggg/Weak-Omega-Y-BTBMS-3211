import R5ZEvenBTSwap
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace R5ZEvenBT
open BTBMS (Forest)
open R5ZStableScanY (sample branch ordinary Y YTree two)
open R5ZRenameBT (least)
open R5Z.HistStart.Bare (bar)
open R5Z.PhysBT (forest)
open R5ZStableBT (encodeHead decodeHead)
open R5Z.Cantor.Queries.LiftRun (toB toY)

/-- 复合实际的稳定头调用。反向弱侧只需给出写原树这一项。 -/
theorem interface (r : Y → Option Forest) (q : Forest → Option Y) (emit : List YTree → Option Y)
    (out : emit [branch] = some sample) :
    toB (resolveY r) sample = some (head 1) ∧ toY (resolveB q emit) (head 1) = some sample := by
  obtain ⟨a,b⟩ := terminal r q emit
  refine ⟨a,?_⟩
  rw [b,out]
  have s : R5ZStableY.stable sample = true := R5ZStableScanY.test_head.2
  simp [s]

theorem example_one : write [ordinary] = some (head 1) ∧ read (head 1) = some [ordinary] ∧
    decodeHead (head 1) = forest [[],bar 0 3,bar 1 2] ∧
    head 1 = forest [R5ZFan.doubleRoot,bar 1 3,bar 2 2] ∧
    R5ZRaisedBT.isHead (head 1) = true :=
  ⟨write_head 1,read_head 1,decoded 1,encoded 1,R5ZRaisedBT.head_iff.mpr (real 1)⟩

#guard write [ordinary] == some (head 1)
#guard (read (head 0)).bind write == some (head 0)
#guard (read (head 1)).bind write == some (head 1)
#guard (read (head 2)).bind write == some (head 2)
#guard (read (head 64)).bind write == some (head 64)
#guard resolveY (fun _ => none) sample == some (head 1)
#guard (read (table 1)).isNone
#guard (read least).isNone
#guard (readBT (forest [[],bar 0 3,[(1,.empty),(0,.empty)]])).isNone
#guard (readBT (forest [[],bar 0 3,bar 1 2,bar 2 2])).isNone
#guard (write [.mk (.odd 0 [(0,blank)] [.mk (.even two initial [blank]) blank]) blank]).isNone
#guard (write [.mk (.odd 0 [(0,blank)] [.mk (.even two least []) blank]) blank]).isNone
#guard (write [.mk (.odd 0 [(1,blank)] (kids 1)) blank]).isNone
#guard (write [.mk (.odd 0 [(0,blank)] [leaf ⟨4,by decide⟩]) blank]).isNone
#guard (readKids [0,2,5] 5 6 [bar 5 2,[(5,.empty),(2,.empty)]]).bind (writeKids [0,2,5] 5) ==
    some [bar 5 2,[(5,.empty),(2,.empty)]]

end R5ZEvenBT
