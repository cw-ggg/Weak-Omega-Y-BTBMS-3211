import R5ZTipTailsLift
import R5ZCantorTails

/-! `alphabet(h,true)` 中的有限表。仅需一次压密后内头调用的事实。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open Reletter (indexTo)
variable {α β : Type} {N : Names α} {M : Names β} {C : Codec α} {D : Codec β}
  {xs : List α}

theorem on_names (p : C.Correct N) (q : D.Correct M) (h : Tagged C xs) :
    On N M (C.moveSmall D) xs := by
  constructor
  · intro x m
    obtain ⟨i,rfl⟩ := h x m
    exact ⟨by rw [Fixed,p.tag,Small.epsilon],_,p.move_tag D i,by rw [Fixed,q.tag,Small.epsilon]⟩
  intro x m y k lt u v e r
  obtain ⟨i,rfl⟩ := h x m
  obtain ⟨j,rfl⟩ := h y k
  rw [p.move_tag] at e r
  rw [← Option.some.inj e,← Option.some.inj r,q.tag,q.tag,← p.tag,← p.tag]
  exact lt

variable [LinearOrder α] [LinearOrder β] {A : Face α} {T : Face β}
  {h x : α} {y : β} {f : α → Option β} {g : β → Option α}

theorem dense_input (a : A.Model N) (r : A.real h) :
    ∃ x, A.dense h = some x ∧ A.Fin x ∧
      A.q.support x = (List.range (A.q.support h).length).map A.c.tag := by
  have v := a.law.valid _ r
  obtain ⟨x,e,w,k,s⟩ := a.law.numbered a.ready.toCorrect r v (fun _ i => i)
  have t := (Named.lower_names (w := ⟨([] : List ℕ),A.q.support h⟩) a.ready v.order).2.2
  exact ⟨x,e,⟨w,k⟩,Option.some.inj (s.symm.trans t)⟩

/-- 缺口由末次回填恢复。只要求压密所得的那一对头能换侧、读回及逐叶换表。 -/
theorem alphabet (a : A.Model N) (b : T.Model M) (v : A.Fin h)
    (low : A.dense h = some x) (run : f x = some y) (back : g y = some x) (r : T.real y)
    (transfer : (A.q.support x).mapM (A.c.moveSmall T.c) = some (T.q.support y)) :
    ∃ z, A.q.applyBlock (A.alphabet T f) (A.c.moveSmall T.c) h = some z ∧
      T.q.applyBlock (T.alphabet A g) (T.c.moveSmall A.c) z = some h ∧ T.Fin z ∧
      T.dense z = some y ∧ (A.q.support h).mapM (A.c.moveSmall T.c) = some (T.q.support z) ∧
      (A.q.support h).filterMap A.c.index = (T.q.support z).filterMap T.c.index := by
  have s := a.law.valid _ v.1
  have q := on_names a.ready.toCorrect b.ready.toCorrect v.2
  have e := (a.law.forward v.1 (Reletter.indexed a.ready.toCorrect s) low).2
  have pos := Reletter.indexed b.ready.toCorrect s
  have table : (A.q.support h).mapM (indexTo T.c (A.q.support h)) = some (T.q.support y) := by
    rw [← Table.map_same (f := fun z => (A.c.low (A.q.support h) z).bind (A.c.moveSmall T.c))
      (fun _ j => Reletter.move_low a.ready.toCorrect T.c j),← Table.map_bind]
    change ((A.q.support h).mapM (indexTo A.c _)).bind _ = _
    rw [e,Option.bind_some,transfer]
  obtain ⟨ys,l⟩ := q.complete
  have fill := fun z (m : z ∈ A.q.support h) => Reletter.refill b.ready.toCorrect l m
  have up := pos.after table q fill
  obtain ⟨z,k,w,t⟩ := b.law.run y r _ up
  have m : (A.q.support h).mapM (A.c.moveSmall T.c) = some (T.q.support z) := by
    rw [← Table.map_same fill,← Table.map_bind,table,Option.bind_some,t]
  have dense : T.dense z = some y := by
    obtain ⟨z',u,_⟩ := b.law.lower b.ready.toCorrect w
    have rev (j : β) (i : j ∈ T.q.support y) :
        (T.c.high ys j).bind (indexTo T.c (T.q.support z)) = some j := by
      obtain ⟨c,p,o⟩ := Table.memberRight (Table.map_iff.mp table) i
      have a := fill c p
      rw [o,Option.bind_some] at a
      rw [a,Reletter.same_index (b.law.valid _ w) m p,o]
    have ret := b.law.compose _ r _ up _ k _ (Reletter.indexed b.ready.toCorrect (b.law.valid _ w))
      _ u some rev
    rw [b.law.identity _ r some (fun _ _ => rfl)] at ret
    exact u.trans ret.symm
  obtain ⟨tag,undo,ids,_⟩ := move_indices a.ready.toCorrect b.ready.toCorrect v.2 m
  refine ⟨z,?_,?_,⟨w,tag⟩,dense,m,ids⟩
  · exact Face.Output.eval b ⟨w,m,by rw [low,Option.bind_some,run,dense]⟩
  exact Face.Output.eval a ⟨v.1,undo,by rw [dense,Option.bind_some,back,low]⟩

end R5ZTipTails
