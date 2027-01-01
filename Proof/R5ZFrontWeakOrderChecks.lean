import R5ZFrontWeakOrder

/-! 先比同价高孩子和不同私价，再核查候选的边界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontWeakOrder.Checks
open R5ZStableLineY R5ZStableScanY
open R5ZTipOrder (Same forestLT)
open R5ZTipOrder.Y (weak)
open R5ZHeadWF (yFace)
open R5ZStableY (stable)
local notation "W" => forestLT weak

theorem high_child :
    Same (· < ·) W [4,8,8] sample [node 0 0,node 0 0] [branch] ∧
    W [node 0 0,node 0 0] [branch] := by
  obtain ⟨f,h,u,_⟩ := family [0,0] (by decide) (by simp) (fun _ => none) (fun _ => none) 0
  have a : Printed [4,8,8] [node 0 0,node 0 0] := actual f h u
  have b := a.same (actual test_head.1 test_head.2 R5ZStableScanY.actual)
  exact ⟨b,b.1.mp (by decide)⟩

theorem private_fee :
    Same (· < ·) W paid Mixed.mixed [paidTree] Mixed.trees ∧ W [paidTree] Mixed.trees ∧
    Same (· < ·) W Mixed.mixed Mixed.mixed Mixed.trees Mixed.trees := by
  have a := actual paid_head.1 paid_head.2 paid_run.2
  have b := actual Mixed.permit.1 Mixed.permit.2 Mixed.run
  exact ⟨a.same b,(a.same b).1.mp (by decide),b.same b⟩

theorem last_gap (d n m : ℕ) : Fits [node d n,node (d+4) m] := by
  refine .cons d n ?_ (.cons _ _ (by simp) .nil)
  intro e k h
  exact (((node_order (d+4) m e k).2.mp (Option.some.inj h)).1.symm).le

theorem written (d : ℕ) : writeY [node 0 0,node d 0] = some [4,8,d+8] := by
  rw [writeY,emit_cons,write_node,Option.bind_some,emit_cons,write_node];rfl

theorem sharp :
    yFace.Fin sample ∧ stable sample = true ∧ read sample = some [branch] ∧
    writeY [node 0 0,node 5 0] = some sample ∧
    W [node 0 0,node 5 0] [branch] ∧ ¬ Fits [node 0 0,node 5 0] ∧
    ¬ Same (· < ·) W sample sample [branch] [node 0 0,node 5 0] := by
  have b : W [node 0 0,node 5 0] [branch] := .rel ((node_order 0 0 0 1).1.mpr (by decide))
  have h : ¬ Same (· < ·) W sample sample [branch] [node 0 0,node 5 0] := by
    intro e
    have m := congrArg List.length (e.2.mp rfl)
    contradiction
  refine ⟨test_head.1,test_head.2,R5ZStableScanY.actual,written 5,b,?_,h⟩
  intro c
  exact h ((actual test_head.1 test_head.2 R5ZStableScanY.actual).same
    (printed_iff.mpr ⟨c,written 5⟩))

theorem reversed : writeY [node 0 0,node 6 0] = some [4,8,14] ∧ sample < [4,8,14] ∧
    W [node 0 0,node 6 0] [branch] :=
  ⟨written 6,by decide,.rel ((node_order 0 0 0 1).1.mpr (by decide))⟩
end R5ZFrontWeakOrder.Checks
