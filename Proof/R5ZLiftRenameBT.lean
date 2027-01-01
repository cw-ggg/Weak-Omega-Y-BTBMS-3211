import R5ZLiftRenameBTInstall

/-! 自有双册升层的换名律，对输入不要求下标有限。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftRenameBT
open BTBMS R5ZSupportBT R5ZZoneBTRun
open R5ZTreeBT (book raiseHead)
open R5Z.Cantor (B Named Queries)
open R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (bFace)
variable {k : R5ZRenameBT.Map} {x y : Forest}

theorem supplied_on (u : Supplied x) (h : Queries.On B B k (supportLeaves x)) :
    ∃ y w, rename k x = some y ∧ Supplied y ∧ (RealHead x → RealHead y) ∧
      (book x).old.mapM k = some (book y).old ∧
      (book x).high.mapM (rename k) = some (book y).high ∧
      raiseHead x = raiseHead y ∧ bRun.stable x = bRun.stable y ∧ bRun.budget x = bRun.budget y ∧
      bRun.raise x = some (book x,w) ∧ bRun.raise y = some (book y,w) := by
  rw [support_exact] at h
  have a := R5ZReletterBT.on_atoms h
  obtain ⟨y,r,v,t⟩ := R5ZRenameBTFull.renamed u a
  obtain ⟨l,_,_,_,e⟩ := natural u a r v
  obtain ⟨hi,lo⟩ := Named.Books.translated.mp l
  obtain ⟨s,b⟩ := R5ZStableBT.rename_test u.1 r
  obtain ⟨z,g,_⟩ := R5ZRaisedBT.raise u
  refine ⟨y,R5ZFan.scanLetters z,r.run,v,t,lo,hi,e,s,b,?_,?_⟩
  · change upB x = _;rw [upB,R5ZRaisedBT.word,g];rfl
  change upB y = _;rw [upB,R5ZRaisedBT.word,←e,g];rfl

theorem promote_on (u : RealHead x) (h : Queries.On B B k (supportLeaves x)) :
    ∃ y w, rename k x = some y ∧ RealHead y ∧
      (book x).old.mapM k = some (book y).old ∧
      (book x).high.mapM (rename k) = some (book y).high ∧
      bRun.stable x = bRun.stable y ∧ bRun.raise x = some (book x,w) ∧
      bRun.raise y = some (book y,w) ∧ bRun.lower (book x) w = some x ∧ bRun.lower (book y) w = some y := by
  obtain ⟨y,w,j,_,t,l,r,_,s,_,a,b⟩ := supplied_on u.1 h
  exact ⟨_,_,j,t u,l,r,s,a,b,lowerBT u a,lowerBT (t u) b⟩

theorem renameRaised_real (u : RealHead x) (h : Queries.On B B k (supportLeaves x))
    (e : rename k x = some y) :
    bRun.stable x = bRun.stable y ∧ ∀ b w, bRun.raise x = some (b,w) →
      ∃ c, bRun.raise y = some (c,w) ∧ b.old.mapM k = some c.old ∧
        b.high.mapM (rename k) = some c.high := by
  obtain ⟨_,_,r,_,l,i,s,p,q,_⟩ := promote_on u h
  obtain rfl := Option.some.inj (r.symm.trans e)
  refine ⟨s,?_⟩
  intro b w g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans g))
  exact ⟨_,q,l,i⟩

theorem renameRaised : bRun.RenameRaised bFace B where
  stable _ u _ h _ e := (renameRaised_real u.1 h e).1
  run _ u _ h _ e := (renameRaised_real u.1 h e).2
end R5ZLiftRenameBT
