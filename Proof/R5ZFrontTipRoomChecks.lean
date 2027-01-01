import R5ZFrontTipRoomJoint
import R5ZFrontTipRoomNative
import R5ZTipRoomChecks

/-! 实例覆盖稀疏旧号、单槽越界、换键和实际旧宽。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
namespace R5ZFrontTipRoom.Checks
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZHeadWF (yFace bFace wellY)
open R5ZTipRoom.Checks (left right)
open R5ZTipExtend (Room Frames)
open R5ZTipDescent.Gap (u uc hc h order finite next_slot compressed)
open R5ZTipStruct (Tip fresh)
open R5ZTipOrder (Shift)
open Weak (Word)
open BTBMS (Forest)

theorem before : J yFace (some u) uc := by
  obtain ⟨_,e,r,_⟩ := R5ZTipDescent.dense Heads.weak_model wellY finite.2
  obtain rfl := Option.some.inj (e.symm.trans order.2.1)
  exact ⟨r,fun _ i => (order.2.2.1.trans order.2.2.2.1).trans_le (le_of_eq (Option.some.inj i))⟩

/-- 旧宽为 0 时，这一合法 Shift 把真下界向上推到界本身。 -/
theorem collision : J yFace (some u) uc ∧
    ¬ Room left right yFace (J yFace (some u)) 0 uc [.dual] [.dual] := by
  refine ⟨before,?_⟩
  intro r
  have i : left.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  have j : right.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  exact lt_irrefl u ((r j _ _ i j rfl 1 (by decide) _ R5ZTipRoom.Checks.moved.2.1 _
    next_slot.1 finite.2).2 u rfl)

/-- 保留旧宽 2 时，从序列首差得到的下降在共同表内保持。 -/
theorem kept : fresh (left.code.headLeaves h) = 2 ∧ hc < u ∧
    Room left right yFace (J yFace (some h)) 2 u [] [] := by
  have a : Frames left yFace := R5ZTipExtend.weak_frames _ _ _
  have v : Parent yFace (some h) h := ⟨finite.1,fun _ i => le_of_eq (Option.some.inj i)⟩
  have w : fresh (left.code.headLeaves h) = 2 := compressed.1
  exact ⟨w,order.2.2.2.1,room a v w.le finite.2 order.2.2.2.2⟩

/-- 前例的一槽在另一真实父头下可以安全移动。 -/
theorem allowed : Room left right yFace (J yFace (some [4,10,15])) 0 uc [.dual] [.dual] ∧
    J yFace (some [4,10,15]) u := by
  have a : Frames left yFace := R5ZTipExtend.weak_frames _ _ _
  have v : Parent yFace (some [4,10,15]) [4,10,15] :=
    ⟨R5ZStableScanY.paid_head.1,fun _ i => le_of_eq (Option.some.inj i)⟩
  have w : fresh (left.code.headLeaves [4,10,15]) = 0 := by
    change fresh ((R5ZTipDepth.sourceY R5ZTipDescent.Gap.port).headLeaves [4,10,15]) = 0
    decide +kernel
  have r : Room left right yFace (J yFace (some [4,10,15])) 0 uc [.dual] [.dual] :=
    room a v w.le before.1 (by decide +kernel)
  have i : left.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  have j : right.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  exact ⟨r,r j _ _ i j rfl 1 (by decide) _ R5ZTipRoom.Checks.moved.2.1 _ next_slot.1 finite.2⟩

open R5ZTipDescent.Gap (zone one port)
open R5ZStableScanY (two)
open R5ZTipCompress.YSide (frame)

/-- 端口用头种类，比较书用有限秩。解名结果逐项相同。 -/
theorem rekey : (R5ZTipDepth.sourceY port).expandTip 0 two uc [.dual] = some (frame.body u,zone) ∧
    left.code.expandTip 0 two uc [.dual] = some (frame.body u,zone) := by
  have sep : R5ZTipCompress.Separate (@Tip.k Word) [.dual] := by
    intro x i y j _
    exact (List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm
  have pool : [Tip.dual] ⊆ left.pool := List.Subset.refl _
  exact ⟨one.write,(expand sep pool two 0 uc).symm.trans one.write⟩
end R5ZFrontTipRoom.Checks
