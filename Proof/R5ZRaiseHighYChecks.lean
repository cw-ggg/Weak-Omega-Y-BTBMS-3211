import R5ZRaiseHighY
import R5ZRaisedInsideYChecks
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZRaiseHighY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5ZRaisedInsideY (nonterminal_head nonterminal)
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics

theorem eight : RealHead [4,8] := by
  have sh : Double [4,8] := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  refine ⟨⟨sh,s,e,?_⟩,_,rfl,by simp [Above]⟩
  intro r d i l y;have := y.start;have := y.width
  have k := y.bound_end;rw [code_n,len,e] at k;change i+d < 4 at k;omega

theorem first_seven {b : Books} {w z : Word} (p : Trace b [1,2,4] w (7::z)) :
    ∃ t, w = 7::t := by
  generalize e : 7::z = v at p
  cases p with
  | done => contradiction
  | keep => cases e;exact ⟨_,rfl⟩
  | hole _ h _ o =>
    have l := List.mem_reverse.mp (List.mem_of_find?_eq_some o)
    simp at l;omega

theorem high_book : (book [4,7,9,7]).high = [[4]] := by
  have d := (R5ZTreeY.directory nonterminal_head.1).1
  apply d.high_order.eq_of_mem_iff (List.pairwise_singleton _ _)
  intro x;rw [d.high,trees,nonterminal.1];rfl


/-- 同一非末片上层列，替换唯一高名。实际反读仍成功，重装的头失去许可。 -/
theorem switch_test :
    let b : Books := ⟨[[4,8]],(book [4,7,9,7]).old⟩
    ∃ bs, LettersOK bs ∧ Letter.Sorted bs ∧ Admissible bs ∧
      promote [4,7,9,7] = some (book [4,7,9,7],bs) ∧
      StrictHigh (book [4,7,9,7]) bs ∧ demote (book [4,7,9,7]) bs = some [4,7,9,7] ∧
      Tables b ∧ Full b (R5ZRenameY.directory bs) ∧ Used b bs [4,8] ∧
      ¬ StrictHigh b bs ∧ (∃ w, Candidate b bs w ∧ ¬ RealHead w) ∧
      ¬ ∃ x, RealHead x ∧ promote x = some (b,bs) := by
  intro b
  obtain ⟨cut,_,ys,z,v,xs,ds,s,_,f,q,adm,back⟩ := nonterminal
  obtain ⟨a,k,o,d,l⟩ := image_iff.mp ⟨_,nonterminal_head,q⟩
  have o' : Tables b := ⟨o.old,List.pairwise_singleton _ _,List.forall_mem_singleton.mpr eight⟩
  have d' : Full b (R5ZRenameY.directory (topped v ds)) := by
    unfold Full at d;rw [high_book] at d;exact d
  have used := (used_iff (f:=[4,8]) d').mpr List.mem_cons_self
  obtain ⟨w,p,_⟩ := construct a k o' d'
  obtain ⟨u,_,e,_,t,_⟩ := p.trace
  have e' := s.body
  rw [lifted,cut] at e'
  have x : u.head? = some 7 := by
    rw [←(List.append_cancel_left (as:=anchor) (f.exec.2.symm.trans e))]
    have y := congrArg List.head? (List.append_cancel_left (as:=anchor) e'.symm)
    cases ys <;> exact y
  obtain ⟨r,rfl,j⟩ := p.shape
  have z₀ : ∃ a, r = 7::a := by
    cases u with
    | nil => contradiction
    | cons i u => obtain rfl := Option.some.inj x;exact first_seven t
  obtain ⟨_,rfl⟩ := z₀
  have bad : ¬ StrictHigh b (topped v ds) := by
    intro h;exact (h _ used _ p.inverse).asymm (List.Lex.cons (List.Lex.rel (by decide)))
  exact ⟨_,a,k,adm,q,l,back,o',d',used,bad,⟨_,p,fun h => bad
    ((strict_iff d' p).mpr ((bound_iff p).mpr ((criterion o' p).1.mp h)))⟩,
    fun h => bad (image_iff.mp h).2.2.2.2⟩
end R5ZRaiseHighY
