import R5ZCoverYStable
import R5ZRaiseHighYChecks
import R5ZRaiseJointYChecks

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZCoverY
open R5Z R5Z.Cantor R5Z.Cantor.Queries.LiftRun R5ZTreeY R5ZZoneYRun R5ZRaisedY R5ZRaiseHighY
open R5Z.Letter (Word Blocks Admissible)

theorem empty_case : CoverY ⟨[],[]⟩ [] ∧ LandsY ⟨[],[]⟩ [] ∧
    ¬ ∃ x, RealHead x ∧ yRun.stable x = true ∧ yRun.raise x = some (⟨[],[]⟩,[]) := by
  have h : RealHead [4] := R5ZRaiseImageY.upper R5ZRaiseImageY.bottom
  have p : yRun.raise [4] = some (⟨[],[]⟩,[]) := rfl
  refine ⟨(of_raise h p).1,⟨_,h,p⟩,?_⟩
  rw [stable_image_iff];simp

theorem eight_case : CoverY ⟨[],[]⟩ [[4,8]] ∧
    (∃! x, RealHead x ∧ yRun.stable x = true ∧ book x = ⟨[],[]⟩ ∧
      yRun.raise x = some (⟨[],[]⟩,[[4,8]]) ∧ yRun.lower ⟨[],[]⟩ [[4,8]] = some x) := by
  have p : yRun.raise [4,8] = some (⟨[],[]⟩,[[4,8]]) := rfl
  have c := (of_raise eight p).1
  exact ⟨c,stable_inverse c rfl (by decide +kernel)⟩

/-- 覆盖不能单独保证实头，甚至在反装与再升层均成功时。 -/
theorem switched : let b : Books := ⟨[[4,8]],(book [4,7,9,7]).old⟩
    ∃ w x, CoverY b w ∧ ¬ LandsY b w ∧ yRun.lower b w = some x ∧
      yRun.raise x = some (b,w) ∧ ¬ RealHead x := by
  intro b
  obtain ⟨w,a,s,_,_,_,_,o,f,_,n,⟨x,p,j⟩,_⟩ := switch_test
  exact ⟨w,x,cover_iff.mpr ⟨a,s,o,f⟩,fun t => n (lands_iff.mp t).2,p.inverse,p.forward,j⟩

/-- 合册中的局部上层词虽能反装，却可能不覆盖任何单头册。 -/
theorem joint_gap : ∃ x w v, RealHead x ∧ R5ZRaiseJointY.joint [4,7,9,7] x = some (w,v) ∧
    Admissible w ∧ yRun.lower (R5ZRaiseJointY.common [4,7,9,7] x) w = some [4,7,9,7] ∧
    ∀ b, ¬ CoverY b w := by
  obtain ⟨x,w,v,h,p,d,_,a,q⟩ := R5ZRaiseJointY.joint_gap
  refine ⟨x,w,v,h,p,a,q,?_⟩
  intro b c
  have f := (cover_iff.mp c).2.2.2
  unfold Full at f
  rw [d] at f
  have l : b.old.length + b.high.length = 1 := by simpa using (congrArg List.length f).symm
  rw [l] at f
  exact (by decide : 1 ≠ 0) (Codec.words_ok.tag_inj (List.cons.inj f).1)
end R5ZCoverY
