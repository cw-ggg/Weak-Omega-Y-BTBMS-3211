import R5ZTipRoom
import R5ZHullDescentChecks

namespace R5ZTipRoom.Checks
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Tip Grade Packet fresh collect)
open R5ZTipExtend (Room Frames)
open R5ZTipOrder (Book Shift)
open R5ZHeadWF (yFace bFace)
open R5Z.Cantor.Weak (Word)
open R5ZTipDepth (Machine)
open BTBMS (Forest)
open R5ZTipDescent (Cut)
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

open R5ZTipDescent.Gap (h hc u uc order stable names next_slot)
open R5ZStableScanY (paid_head)

theorem gap : Short yFace h hc 2 u ∧ hc < u ∧ Domain yRun yFace hc u ∧ ¬ Domain yRun yFace hc h := by
  obtain ⟨v,r⟩ := R5ZTipDescent.Gap.finite
  have old : ∀ i < 2, yFace.c.tag i ∈ yFace.q.support u → yFace.c.tag i ∈ yFace.q.support h := by
    intro i _
    change yFace.c.tag i ∈ R5ZZoneYRun.supportLeaves u → yFace.c.tag i ∈ R5ZZoneYRun.supportLeaves h
    rw [names.1,names.2];exact id
  have width : ∀ i, yFace.c.tag i ∈ yFace.q.support h → i < 2 :=
    (R5ZTipDescent.width Heads.weak_model v (m:=2) (by decide +kernel) 2).mp le_rfl
  have s := (R5ZTipRoom.compare Heads.weak_model v order.1 width r old).mpr order.2.2.2.2
  obtain ⟨w,t,_,out⟩ := canon R5ZHullDescent.weak v stable.1 order.1
  exact ⟨s,order.2.2.2.1,R5ZHullDescent.weak.hull_dense w t r
    (below R5ZHullDescent.weak v r old s),out⟩

private theorem pool {X : Type} [LinearOrder X] [SizeOf X] (s : R5ZTipOrder.Side X) :
    R5ZTipOrder.All (R5ZTipOrder.Valid s).tip [.dual] := by
  intro t i
  obtain rfl := List.mem_singleton.mp i
  exact ⟨1,trivial⟩

noncomputable def left := R5ZTipOrder.weak [.dual] (pool _) 3
noncomputable def right := R5ZTipOrder.regular [.dual] (pool _) 3

/-- 一枚高名，两个有序表，起点从 0 提到 1，实际重标从 uc 得到 u。 -/
theorem moved : Room left right yFace (Domain yRun yFace [4,10,15]) 0 uc [.dual] [.dual] ∧
    Shift 0 1 ([.dual] : List (Tip Word)) ([.dual] : List (Tip Forest)) [.dual] [.dual]
      (R5ZTipDescent.reserve 0 Nat.succ) ∧ Domain yRun yFace [4,10,15] u := by
  obtain ⟨_,e,r,_⟩ := R5ZTipDescent.dense Heads.weak_model R5ZHeadWF.wellY R5ZTipDescent.Gap.finite.2
  obtain rfl := Option.some.inj (e.symm.trans order.2.1)
  have a : Frames left yFace := R5ZTipExtend.weak_frames _ _ _
  have j := R5ZHullDescent.weak.hull paid_head.1 paid_head.2 r (by decide +kernel)
  have o : left.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  have p : right.Ordered [.dual] := ⟨List.Subset.refl _,by simp⟩
  have room0 : Room left right yFace (Domain yRun yFace [4,10,15]) 0 uc [.dual] [.dual] :=
    room R5ZHullDescent.weak a j
  have shift : Shift 0 1 ([.dual] : List (Tip Word)) ([.dual] : List (Tip Forest)) [.dual] [.dual]
      (R5ZTipDescent.reserve 0 Nat.succ) := by
    refine ⟨by simp,R5ZTipDescent.mono _ (strictMono_nat_of_lt_succ fun _ => by omega),?_⟩
    intro i x y k l
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.getElem?_eq_some_iff.mp k).choose)
    exact ⟨0,rfl,k,l⟩
  exact ⟨room0,shift,room0 p _ _ o p rfl 1 (by decide) _ shift u next_slot.1 R5ZTipDescent.Gap.finite.2⟩
end R5ZTipRoom.Checks
