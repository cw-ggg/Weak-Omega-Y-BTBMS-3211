import R5ZCantorLiftJoint
import R5ZRaiseExactY
import R5ZCoverY

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZLiftJointY
open R5Z.Cantor R5Z.Cantor.Queries.LiftRun R5ZHeadWF R5ZZoneYRun R5ZRaisedY
open R5Z.Letter (Word Blocks)
open R5ZRaiseExactY (Input Merge JointPrice)
open R5ZRaiseJointY (remap relabel)
variable {b c d : Books} {w v : Blocks} {x y : Word}

/-- 有序合册的两段分别由成员关系唯一确定。 -/
theorem union_eq (m : Merge b c d) : unionBook b c = d := by
  have part {α : Type} [LinearOrder α] {s t u : List α} (o : u.Pairwise (· < ·)) (e : ∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ t) :
      ((s ++ t).insertionSort (· ≤ ·)).dedup = u := by
    let l := (s ++ t).insertionSort (· ≤ ·)
    have a : l.dedup.Pairwise (· ≤ ·) := (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist l)
    have h := List.Pairwise.imp₂ (fun _ _ k q => lt_of_le_of_ne k q) a (List.nodup_dedup l)
    exact h.eq_of_mem_iff o (fun x => by simp [l,e x])
  exact congrArg₂ Named.Books.mk (part m.left.dst.high m.high) (part m.left.dst.old.order m.old)

theorem input_of_cover (a : CoverY c v) : Input c v := by
  obtain ⟨l,s,t,f⟩ := R5ZCoverY.cover_iff.mp a
  exact ⟨l,s,t,f⟩

/-- 右边只需覆盖。合册及比较均在判定右边的实头许可之前完成。 -/
theorem joint_iff (h : RealHead x) (p : promote x = some (b,w)) (i : Input c v) :
    JointLT yFace b w c v ↔ ∃ u t, JointPrice x c v u t ∧ u < t := by
  obtain ⟨_,q,_⟩ := i.merge h
  obtain ⟨_,r,_⟩ := R5ZCoverY.real h
  have e := (Prod.mk.inj (Option.some.inj (p.symm.trans r))).1
  subst b
  change (∃ u t, w.mapM (rename (relabel (book x) (unionBook (book x) c))) = some u ∧
    v.mapM (rename (relabel c (unionBook (book x) c))) = some t ∧ u < t) ↔ _
  constructor
  · rintro ⟨u,t,l,r,k⟩
    rw [union_eq q] at l r
    exact ⟨u,t,⟨_,q,by simpa only [remap,p,Option.bind_eq_bind,Option.bind_some] using l,r⟩,k⟩
  rintro ⟨u,t,⟨_,m,l,r⟩,k⟩
  rw [union_eq m]
  exact ⟨u,t,by simpa only [remap,p,Option.bind_eq_bind,Option.bind_some] using l,r,k⟩

theorem compare_candidate (h : RealHead x) (p : promote x = some (b,w))
    (a : R5ZRaiseHighY.Candidate c v y) : x < y ↔ JointLT yFace b w c v := by
  rw [joint_iff h p (R5ZRaiseExactY.of_candidate a)]
  constructor
  · intro l
    obtain ⟨_,_,q⟩ := R5ZRaiseExactY.compare a h
    exact ⟨_,_,q.price,q.lt.mp l⟩
  rintro ⟨_,_,q,l⟩
  exact (R5ZRaiseExactY.order a h q).1.mpr l

theorem imageOrder : ImageOrder yRun yFace Y R5ZYFirst.Native where
  compare x y h k b w c v p q := by
    obtain ⟨_,a,_⟩ := (input_of_cover (R5ZCoverY.of_raise k q).1).candidate
    obtain rfl := Option.some.inj (a.inverse.symm.trans (lowerY k q))
    exact compare_candidate h p a
  image c v a := by
    change CoverY c v at a
    have i := input_of_cover a
    change LandsY c v ↔ _
    rw [R5ZCoverY.lands_iff,and_iff_right a,←i.strict_high,i.strict_iff]
    constructor
    · intro k x m
      have h := a.real x m
      obtain ⟨_,p,_⟩ := R5ZCoverY.real h
      exact ⟨_,_,p,(joint_iff h p i).mpr (k _ m)⟩
    intro k x m
    obtain ⟨_,_,p,l⟩ := k _ m
    exact (joint_iff (a.real x m) p i).mp l

end R5ZLiftJointY
