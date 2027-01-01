import R5ZCantorLiftJoint
import R5ZCoverBT
import R5ZRaiseJointBT

/-! 两个实头的共同计价，以及对尚无原像的覆盖词的检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZLiftJointBT
open BTBMS (Forest)
open R5Z.Cantor (B)
open R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (bFace)
open R5ZSupportBT (Supplied)
open R5ZZoneBTRun (RealHead)
open R5ZTreeBT (book)
open R5ZRaiseJointBT (Below remap unite)
open R5ZCoverBT (raise_iff)
variable {b c : BBook} {w v : List Forest} {x y : Forest}

theorem joint_iff : JointLT bFace b w c v ↔
    ∃ u t, remap b (unite b c) w = some u ∧ remap c (unite b c) v = some t ∧ u < t := Iff.rfl

theorem compare (p : RealHead x) (q : RealHead y) (e : bRun.raise x = some (b,w))
    (g : bRun.raise y = some (c,v)) : x < y ↔ JointLT bFace b w c v := by
  obtain ⟨rfl,i⟩ := raise_iff.mp ⟨p,e⟩
  obtain ⟨rfl,j⟩ := raise_iff.mp ⟨q,g⟩
  obtain ⟨_,_,_,a,k,r,_⟩ := R5ZRaiseJointBT.pair_run i j
  rw [joint_iff,r]
  constructor
  · exact fun l => ⟨_,_,a.mapped,k.mapped,l⟩
  rintro ⟨_,_,u,t,l⟩
  rwa [← Option.some.inj (u.symm.trans a.mapped),← Option.some.inj (t.symm.trans k.mapped)]

theorem below_iff (h : RealHead x) : Below x c v ↔
    ∃ b w, bRun.raise x = some (b,w) ∧ JointLT bFace b w c v := by
  constructor
  · rintro ⟨w,u,t,e,a,k,r⟩
    exact ⟨book x,w,(raise_iff.mpr ⟨rfl,e⟩).2,joint_iff.mpr ⟨u,t,a,k,r⟩⟩
  rintro ⟨b,w,e,g⟩
  obtain ⟨rfl,i⟩ := raise_iff.mp ⟨h,e⟩
  obtain ⟨u,t,a,k,r⟩ := joint_iff.mp g
  exact ⟨w,u,t,i,a,k,r⟩

theorem imageOrder : ImageOrder bRun bFace B Supplied where
  compare _ _ p q _ _ _ _ e g := compare p q e g
  image c v h := by
    change CoverB c v at h
    change LandsB c v ↔ _
    rw [R5ZCoverBT.lands_iff,and_iff_right h,
      R5ZRaiseJointBT.strict_iff ((R5ZCoverBT.cover_iff c v).mp h)]
    exact forall_congr' fun x => forall_congr' fun m => below_iff (h.real x m)
end R5ZLiftJointBT
