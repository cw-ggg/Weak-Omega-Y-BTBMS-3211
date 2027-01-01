import R5ZRaiseJointY
import R5ZRaisedInsideYChecks
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZRaiseJointY
open R5Z R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZYZone R5Z.Cantor R5Z.Cantor.Codec
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaisedInsideY (nonterminal_head)
open R5ZRaiseImageY (gapLetter gap_data gap_directory raw_inverse)

theorem first_book : (book [4,7,9,7]).old = [] ∧ (book [4,7,9,7]).high = [[4]] := by
  have k := (R5ZTreeY.directory nonterminal_head.1).1
  refine ⟨k.old.trans ?_,?_⟩
  · rfl
  apply k.high_order.eq_of_mem_iff (List.pairwise_singleton _ _)
  intro x;rw [k.high];rfl

theorem gap_head : ∃ w, RealHead w ∧ (book w).high = [] ∧ (book w).old = [words.tag 1] := by
  obtain ⟨_,_,h,k,m,_⟩ := raw_inverse (bs:=[gapLetter]) (List.forall_mem_singleton.mpr gap_data.1)
    (List.pairwise_singleton _ _)
  exact ⟨_,h,k,m.trans gap_directory⟩

/-- 另一头的旧名占用第零位。非末片中的 [4] 由第零位移到第一位。 -/
theorem joint_gap : ∃ w bs ds, RealHead w ∧ joint [4,7,9,7] w = some (bs,ds) ∧
    R5ZRenameY.directory bs = [words.tag 1] ∧ R5ZRenameY.directory ds = [words.tag 0] ∧
    Admissible bs ∧ demote (common [4,7,9,7] w) bs = some [4,7,9,7] := by
  obtain ⟨w,h,g,k⟩ := gap_head
  obtain ⟨bs,ds,p,a,b,_⟩ := joint_run nonterminal_head h
  obtain ⟨u,v⟩ := union nonterminal_head.1 h.1
  have l : (common [4,7,9,7] w).old = [words.tag 1] := by
    apply a.ext.dst.old.order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;simp [u,first_book.1,k]
  have r : (common [4,7,9,7] w).high = [[4]] := by
    apply a.ext.dst.high.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;simp [v,first_book.2,g]
  have y : R5ZRenameY.directory bs = [words.tag 1] := by
    apply (R5ZRenameY.directory_valid a.internal).order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;rw [a.directory,l,r,first_book.1,first_book.2];simp
  refine ⟨w,bs,ds,h,p,y,?_,a.allowed.resolve_left ?_,a.inverse⟩
  · apply (R5ZRenameY.directory_valid b.internal).order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;rw [b.directory,l,g,k];simp
  intro e;rw [e] at y;exact (by simp : ([] : Blocks) ≠ [words.tag 1]) y
end R5ZRaiseJointY
