import R5ZCantorLiftFrontierRecord
/-! The reverse forest starts at the correct original width even before
licensing the proposed head. -/
set_option autoImplicit false
set_option maxHeartbeats 4550000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book)
open R5ZTipStruct (Tip fresh resolveTrees)
open R5ZFrontTipRoom (Fits Parent Keys code)
open R5ZTipDepth (Machine limit inner)
open R5ZTipRoom (pass)
open R5ZTipExtend (Frames)
open R5ZFrontBound (J)
open R5ZTipTails (Represents)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : Book α} {B : Book β} {F : Face α} {D : Face β}
  {R : LiftRun α} {S : LiftRun β} {P : Machine α β} {Q : Machine β α}
  {x : α} {y : β} {l : Trees α} {r : Trees β} {h : Option α} {k : Option β}
  {log : List (α × β)}

theorem aligned (a : Frames A F) (b : Frames B D) (v : Parent F h x)
    (fit : Fits A B R S P x l) (i : Represents F P.src x l) (j : Represents D P.dst y r)
    (t : LeavesAgree P.src P.dst l r) :
    Tracks F D x y ∧ Tracks D F y x ∧ P.src.headLeaves x = P.dst.headLeaves y := by
  have sx : (F.q.support x).Pairwise (· < ·) := by rw [← a.support]; exact Table.sorted _
  have sy : (D.q.support y).Pairwise (· < ·) := by rw [← b.support]; exact Table.sorted _
  obtain ⟨e,f⟩ := support a.model.ready b.model.ready sx sy i j t
  refine ⟨e,f,?_⟩
  obtain ⟨_,_,src,dst,_⟩ := fit.2.2.1
  rw [src,dst]
  change A.code.headLeaves x = B.code.headLeaves y
  rw [a.leaves,b.leaves]
  exact (R5ZTipTails.move_indices a.model.ready.toCorrect b.model.ready.toCorrect v.1.2 e).2.2.1

structure Use (A : Book α) (B : Book β) (R : LiftRun α) (S : LiftRun β)
    (F : Face α) (D : Face β) (P : Machine α β) (x : α) (y : β)
    (l : Trees α) (r : Trees β) : Prop where
  left : Frames A F
  right : Frames B D
  fit : Fits A B R S P x l
  src : Represents F P.src x l
  dst : Represents D P.dst y r
  entry : R5ZTipDescent.Entry F P x
  trace : Trace R S P x y l r

variable (u : Use A B R S F D P x y l r) (v : Parent F h x)
    (pair : Pair F D F.Fin D.Fin (limit R S P) (limit S R Q) (J F h) (J D k))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
include u v pair nat

theorem Use.tracks : Tracks F D x y ∧ Tracks D F y x ∧ P.src.headLeaves x = P.dst.headLeaves y := by
  obtain ⟨_,mv⟩ := u.trace.move
  have j := restore u.left u.right v pair nat u.fit u.entry u.trace.read mv (R5ZFrontTipRoom.cost B)
  exact aligned u.left u.right v u.fit u.src u.dst j.2.2.1

theorem Use.reverse {key : Tip β → ℕ} (ks : Keys B key) (kd : P.dst = code B key)
    (mv : resolveTrees P.src P.dst (callback R S P) x (P.fuel x l) l = some (log,r)) :
    resolveTrees P.dst P.src (callback S R Q) y (P.fuel x l) r = some (log.map Prod.swap,l) ∧
    log.map Prod.fst = inner P x ∧
    ∀ t ∈ log, J F h t.1 ∧ J D k t.2 ∧ limit R S P t.1 = some t.2 ∧
      limit S R Q t.2 = some t.1 ∧ Tracks F D t.1 t.2 := by
  obtain ⟨calls,entries,t,e⟩ := restore u.left u.right v pair nat u.fit u.entry u.trace.read mv ks
  have w := (aligned u.left u.right v u.fit u.src u.dst t).2.2
  refine ⟨?_,calls,?_⟩
  · rw [resolveTrees,←w,kd,callback,u.fit.1,u.fit.2.1]
    exact e
  intro p i
  obtain ⟨j,b⟩ := entries p i
  obtain ⟨d,f⟩ := pair.send.result j b
  exact ⟨j,d,b,pair.undo _ j _ b,f⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
