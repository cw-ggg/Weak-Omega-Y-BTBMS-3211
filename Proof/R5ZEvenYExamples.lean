import R5ZEvenYNested
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZEvenY.Examples
open R5Z R5ZStableScanY R5ZTipStruct
open R5ZRenameBT (least)
open BTBMS (Forest)

/-- 直接按两端公共树形接回调。 -/
theorem branch_run (r : Y → Option Forest) (q : Forest → Option Y) (d : Forest) :
    (read sample).bind (resolveTrees yCodec bCodec (go r) sample 4) =
      some ([([4],least)],[ordinary]) ∧
    resolveTrees bCodec yCodec (back q) d 4 [ordinary] = some ([(least,[4])],[branch]) ∧
    fromB q d [ordinary] = some [4,8,13] ∧
    (resolveTrees bCodec yCodec (back q) d 4 [ordinary]).bind
      (fun a => writeOriginal a.2) = some [1,2,4,8,13] := callback true r q d

theorem base_run (q : Forest → Option Y) (d : Forest) :
    fromB q d [.mk (.odd 0 [(0,.mk [] .empty)] []) (.mk [] .empty)] = some [4,8] ∧
    writeOriginal [.mk (.odd 0 [(0,empty)] []) empty] = some [1,2,4,8] :=
  ⟨(common_inverse q d).1,(common_inverse q d).2.2⟩

theorem guards :
    block 3 evenTree = none ∧
    block 3 (host [] [.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4,-4]) []) empty]) = none ∧
    block 3 (host [] [.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) [empty]) empty]) = none ∧
    block 3 (host [] [.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) []) (.mk [] [1])]) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

#guard fromB (fun _ => none) .empty [ordinary] == some sample
#guard writeOriginal [branch] == some [1,2,4,8,13]
#guard writeOriginal [R5ZStableLineY.tree 0 0] == some [1,2,4,8]
#guard ((readEven [4,8,13,20,28]).bind writeOriginal) == some [1,2,4,8,13,20,28]
end R5ZEvenY.Examples
