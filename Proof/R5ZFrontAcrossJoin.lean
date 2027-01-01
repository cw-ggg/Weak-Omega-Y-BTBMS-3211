import R5ZFrontAcrossSelf

/-! 先构造一个方向。回读只需前层调用的回读，两个结论均不使用新像的严格界。 -/
namespace R5ZFrontAcross
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Named (Books)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T : β → Prop}
  {r : α → Option β} {g : β → Option α}
  {b : Books α α} {w : List α} {h : Option α} {k : Option β} {n : ℕ} {x : α}
  (s : Source A F N S U h) (right : RenameTree D G M T) (d : Rules D G M T)
  (prep : A.Prepares D F.Fin)
  (m : Local A D F G N M S T (Slice A F h n) (Slice D G k n) (A.head D r))
  (sq : Square A D (Slice A F h n) (A.head D r))
  (st : A.Preserves D (Slice A F h n) (A.head D r))
include s right d prep m sq st

theorem forward (l : Slice A F h (n+1) x) (j : A.stable x = false)
    (i : A.raise x = some (b,w)) :
    ∃ y c v, A.head D r x = some y ∧ D.Level G (n+1) y ∧ Tracks F G x y ∧
      D.stable y = false ∧ A.transfer D (A.head D r) b w = some (c,v) ∧
      D.raise y = some (c,v) ∧ ∀ z, D.Calls c v z → Slice D G k n z := by
  have p := s.localPiece l i
  obtain ⟨c,v,e,_⟩ := m.move prep l.2.fin i p
  obtain ⟨y,q,t,o,u,calls,_⟩ := lower s right m d sq l i e
  have neg : D.stable y = false := by
    by_contra! bad
    have back := (s.self _ l.2.fin.1 _ _ i).mpr ((Local.self s.toRules d m p e st).mpr
      ((d.self _ q.1 _ _ o).mp (by simpa using bad)))
    simp [j] at back
  have level := level_succ.mpr ⟨q,.inr ⟨c,v,o,fun z mem => (calls z mem).2⟩⟩
  exact ⟨_,_,_,s.declines.apply l.2.fin j i e u,level,t,neg,e,o,calls⟩

theorem join (ret : Returns (Slice A F h n) (A.head D r) (D.head A g))
    (l : Slice A F h (n+1) x) (j : A.stable x = false) (i : A.raise x = some (b,w)) :
    ∃ y c v, A.head D r x = some y ∧ D.Level G (n+1) y ∧ Tracks F G x y ∧
      D.head A g y = some x ∧ D.stable y = false ∧
      A.transfer D (A.head D r) b w = some (c,v) ∧ D.raise y = some (c,v) ∧
      ∀ z, D.Calls c v z → Slice D G k n z := by
  obtain ⟨y,c,v,u,q,t,neg,e,o,calls⟩ := forward s right d prep m sq st l j i
  exact ⟨_,_,_,u,q,t,d.declines.apply q.fin neg o (m.back (s.localPiece l i) e ret)
    (s.lower _ l.2.fin.1 _ _ i),neg,e,o,calls⟩
end R5ZFrontAcross
