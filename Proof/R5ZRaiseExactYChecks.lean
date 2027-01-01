import R5ZRaiseExactY
import R5ZRaiseHighYChecks
import R5ZRaiseJointYChecks
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY

/-- 仍用同一非末片上层词。换高名后，两列成功产生而严格号反转。 -/
theorem switch :
    let b : Books := ⟨[[4,8]],(book [4,7,9,7]).old⟩
    ∃ bs w xs ys, Input b bs ∧ Strict (book [4,7,9,7]) bs ∧ Candidate b bs w ∧
      ¬ RealHead w ∧ JointPrice [4,8] b bs xs ys ∧ joint [4,8] w = some (xs,ys) ∧
      ys < xs ∧ ¬ Strict b bs := by
  intro b
  obtain ⟨bs,a,s,_,g,_,_,o,d,_,_,⟨w,p,n⟩,bad⟩ := R5ZRaiseHighY.switch_test
  have i : Input b bs := ⟨a,s,o,d⟩
  obtain ⟨f,m,xs,ys,j,l⟩ := i.rejected.mp bad
  obtain rfl := List.mem_singleton.mp m
  exact ⟨_,_,_,_,i,(image_iff.mp ⟨_,R5ZRaisedInsideY.nonterminal_head,g⟩).2,p,n,j,
    (joint_iff p R5ZRaiseHighY.eight).mp j,l,fun k => n ((criterion p).1.mpr k)⟩

/-- 带一个旧名的另一枚实头与未获许可的候选合册，候选的高名从 0 移到 1。 -/
theorem gap :
    let b : Books := ⟨[[4,8]],(book [4,7,9,7]).old⟩
    ∃ bs w f xs ys, Candidate b bs w ∧ ¬ RealHead w ∧ RealHead f ∧
      Compared f b bs w xs ys ∧ R5ZRenameY.directory bs = [words.tag 0] ∧
      R5ZRenameY.directory xs = [words.tag 0] ∧ R5ZRenameY.directory ys = [words.tag 1] ∧
      demote (common f w) ys = some w := by
  intro b
  obtain ⟨bs,w,_,_,i,_,p,n,_⟩ := switch
  obtain ⟨f,h,g,k⟩ := gap_head
  obtain ⟨xs,ys,t⟩ := R5ZRaiseExactY.compare p h
  have e := R5ZRaiseExactY.merge p h
  have old : b.old = [] := first_book.1
  have high : b.high = [[4,8]] := rfl
  have l : (common f w).old = [words.tag 1] := by
    apply e.left.dst.old.order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;simp [e.old,k,first_book.1]
  have r : (common f w).high = [[4,8]] := by
    apply e.left.dst.high.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;simp [e.high,g]
  refine ⟨_,_,_,_,_,p,n,h,t,?_,?_,?_,t.right.inverse⟩
  · have a := i.full;unfold Full at a;rw [old,high] at a;exact a
  · apply (R5ZRenameY.directory_valid t.left.internal).order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;rw [t.left.directory,l,g,k];simp
  have j : reindex b (common f w) 0 = some 1 := by
    have d : b.high[0]? = some [4,8] := rfl
    have y : (common f w).high[0]? = some [4,8] := by rw [r];rfl
    have z := e.right.top ((Table.lookup e.right.src.high).mpr d) ((Table.lookup e.right.dst.high).mpr y)
    rw [old,l] at z;exact z
  apply (R5ZRenameY.directory_valid t.right.internal).order.eq_of_mem_iff (List.pairwise_singleton _ _)
  intro x;rw [t.right.support,UsedTag,List.mem_singleton]
  constructor
  · rintro ⟨l,k,m,u,y⟩
    change l < b.old.length+b.high.length at m
    rw [old,high] at m
    obtain rfl : l = 0 := Nat.lt_one_iff.mp m
    obtain rfl := Option.some.inj (j.symm.trans u);exact y
  exact fun y => ⟨0,1,by change 0 < b.old.length+b.high.length;rw [old,high];decide,j,y⟩

/-- 空高册时严格检查没有额外门槛。 -/
theorem low {b : Books} {bs : Blocks} (i : Input b bs) (k : b.high = []) :
    ∃! w, RealHead w ∧ promote w = some (b,bs) := i.exact.mpr (by simp [k])
end R5ZRaiseExactY
