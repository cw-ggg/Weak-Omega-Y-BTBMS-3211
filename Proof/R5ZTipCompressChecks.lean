import R5ZTipCompress

namespace R5ZTipCompress.Checks
open R5ZTipStruct R5Z.Cantor.Codec
open R5ZFan R5ZBTZone
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem joint :
    let a : Tip ℕ := .odd 0 [] []
    let b : Tip ℕ := .odd 1 [] []
    let d : Tip ℕ := .dual
    let l := [d,a,d,b,a]
    alphabet (rank (fun s t => decide (s.k < t.k)) l) l = some [a,b,d] := rfl

theorem weak :
    let k : Grade := ⟨0,by decide⟩
    let c := codec words YSide.frame Tip.k 2
    let b := YSide.frame.body [4,7,8]
    let w := [Packet.mk [] [1]]
    c.compressTip 0 k b w = some ([4,7,8],[]) ∧
    c.expandTip 0 k [4,7,8] [] = some (b,w) ∧
    (codec words YSide.frame Tip.k 0).compressTip 0 k b w = none ∧
    c.compressTip 0 k b [] = none := ⟨rfl,rfl,rfl,rfl⟩

/- 两个实际占位，共用同一双宿主。旧名 0 保留，缺失的 1 不能被填入。 -/
#guard
  let c := codec words YSide.frame Tip.k 3
  let k : Grade := ⟨0,by decide⟩
  let b := YSide.frame.body [4,7,8,7,8,7]
  let w := [Packet.mk [.mk .dual (.mk [.mk (.odd 0 [] []) (.mk [] [])] [])] [1,2,4],
    .mk [.mk .dual (.mk [] [])] []]
  match c.compressTip 2 k b w with
  | some (h,as) =>
    as.map Tip.k == [1,doubleHost] && c.headLeaves h == [0,2,3] &&
      (c.expandTip 2 k h []).isNone &&
      match c.expandTip 2 k h as with
      | some (v,[.mk [.mk .dual (.mk [.mk (.odd 0 [] []) (.mk [] [])] [])] [1,2,4],
          .mk [.mk .dual (.mk [] [])] []]) => v == b
      | _ => false
  | _ => false

theorem ordinary :
    let k : Grade := ⟨0,by decide⟩
    let c := codec forests BT.frame Tip.k 2
    let b := BT.frame.body (.node [doubleRoot,bare 1])
    let w := [Packet.mk [.mk .dual (.mk [] BTBMS.Tree.empty)] BTBMS.Tree.empty]
    let h : BTBMS.Forest := .node [doubleRoot,bare 1,bare 2 ++ bare 2]
    c.compressTip 0 k b w = some (h,[.dual]) ∧
    c.expandTip 0 k h [.dual] = some (b,w) ∧
    (stage c c ⟨some,some⟩ 0 2).convertTip (.even k b w) =
      some ([(h,h)],.even k b w) := ⟨rfl,rfl,rfl⟩
end R5ZTipCompress.Checks
