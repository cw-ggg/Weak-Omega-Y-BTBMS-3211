import R5ZRaiseSelfY
import R5ZRaiseJointYChecks
import R5ZRaiseHighYChecks

/-! 单头的局部条件不能直接用于共同表。 -/
set_option maxHeartbeats 2000000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY R5ZStableY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)

theorem fixed_eight : stable [4,8] = true ∧ promote [4,8] = some (book [4,8],[[4,8]]) := by
  have s : stable [4,8] = true := by decide +kernel
  exact ⟨s,(literalSelf R5ZRaiseHighY.eight).mpr ⟨s,rfl⟩⟩

theorem separate_failure :
    let f := fun _ : Word => some (words.tag 0)
    ∃ w z bs, RealHead w ∧ RealHead z ∧
      supportLeaves w = [words.tag 1] ∧ supportLeaves z = [words.tag 0] ∧
      Queries.On Y Y f (supportLeaves w) ∧ Queries.On Y Y f (supportLeaves z) ∧
      rename f w = some z ∧ rename f z = some z ∧
      promote w = some (book w,bs) ∧ promote z = some (book z,bs) ∧
      joint w z ≠ joint z z := by
  intro f
  obtain ⟨w,a,h,l⟩ := gap_head
  have j : supportLeaves w = [words.tag 1] := by
    apply (word_ready.valid (native_names a.1)).order.eq_of_mem_iff (List.pairwise_singleton _ _)
    intro x;rw [show words.directory (names w) = supportLeaves w from rfl,R5ZRaiseTagsY.support_book a,h,l];simp
  have k : Queries.On Y Y f (supportLeaves w) := by
    rw [j]
    refine ⟨fun x m => ?_,?_⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨by rw [Queries.Fixed,words_ok.tag,Small.epsilon],_,rfl,by rw [Queries.Fixed,words_ok.tag,Small.epsilon]⟩
    intro x m y n lt
    obtain rfl := List.mem_singleton.mp m
    obtain rfl := List.mem_singleton.mp n
    exact (lt_irrefl _ lt).elim
  obtain ⟨z,bs,e,b,_,_,_,_,p,q,_,_⟩ := promote_on a k
  have t := aligned a.1 (R5ZReletterY.increasing k) e
  rw [j] at t
  have y : supportLeaves z = [words.tag 0] := (Option.some.inj t).symm
  have id : ∀ x ∈ supportLeaves z, f x = some x := by
    intro x m;rw [y] at m;obtain rfl := List.mem_singleton.mp m;rfl
  have r := R5ZReletterY.identity b id
  have v : Queries.On Y Y f (supportLeaves z) := by
    refine ⟨fun x m => ⟨(word_ready.valid (native_names b.1)).fixed _ m,x,id _ m,
      (word_ready.valid (native_names b.1)).fixed _ m⟩,?_⟩
    intro x m y n lt u v g h
    rw [←Option.some.inj ((id _ m).symm.trans g),←Option.some.inj ((id _ n).symm.trans h)];exact lt
  refine ⟨_,_,_,a,b,j,y,k,v,e,r,p,q,?_⟩
  intro eq
  obtain ⟨_,_,o,_,_,_,s⟩ := order a b p q
  obtain ⟨_,_,o',_,_,_,s'⟩ := order b b q q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (o.symm.trans (eq.trans o')))
  have same := congrArg supportLeaves (s.mpr (s'.mp rfl))
  rw [j,y] at same
  exact (by decide : 1 ≠ 0) (words_ok.tag_inj (List.cons.inj same).1)

end R5ZRaiseSelfY
