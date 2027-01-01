import R5ZCantorLiftFrontierUndo
/-! The actual machine trace and the comparison trace agree at the same
starting number, fuel, output and log. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book Local All)
open R5ZTipStruct (Tip forest fresh resolveTrees)
open R5ZFrontTipRoom (Bounds Fits Parent Keys code order_local trees stages)
open R5ZTipDepth (Machine limit inner batch_eq)
open R5ZTipRoom (pass)
open R5ZTipExtend (Frames Below)
open R5ZFrontBound (J)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : Book α} {B : Book β} {F : Face α} {D : Face β}
  {R : LiftRun α} {S : LiftRun β} {P : Machine α β} {Q : Machine β α}
  {x : α} {y : β} {l : Trees α} {r : Trees β} {h : Option α} {k : Option β}
  {log : List (α × β)}

theorem record (a : Frames A F) (b : Frames B D) (v : Parent F h x)
    (seg : Segment F D (J F h) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (fit : Fits A B R S P x l) (enter : R5ZTipDescent.Entry F P x)
    (read : P.read x = some l)
    (mv : resolveTrees P.src P.dst (callback R S P) x (P.fuel x l) l = some (log,r)) :
    let m := fresh (P.src.headLeaves x)
    let f := pass A B (limit R S P)
    log.map Prod.fst = inner P x ∧
      forest A.code B.code f m (P.fuel x l) l = some (log,r) ∧
      ∃ p, Local A B (Below (J F h) (limit R S P)) f p m ∧ All p.tree l := by
  obtain ⟨ra,sb,⟨ka,kb,src,dst,oa,ob⟩,p,all,t⟩ := fit
  have calls : log.map Prod.fst = inner P x := by
    rw [inner,read]
    exact ((R5ZTipDepth.trace P.src P.dst (R.site.c.changeSmall S.site.c) (limit R S P)
      (limit R S P) _ _ l).log _ _ mv).1
  rw [resolveTrees,callback,src,dst,ra,sb] at mv
  let m := fresh (A.code.headLeaves x)
  let n := P.fuel x l
  have raw : forest (code A ka) (code B kb) (pass A B (limit R S P)) m n l = some (log,r) := mv
  have go : forest A.code B.code (pass A B (limit R S P)) m n l = some (log,r) :=
    (batch_eq (fun x i => (stages oa ob t n).2.1 _ (all x i))).symm.trans raw
  have scan := ((R5ZTipDepth.trace A.code B.code (A.C.changeSmall B.C) (limit R S P)
    (limit R S P) m n l).log _ _ go).1
  rw [src]
  refine ⟨calls,go,_,order_local a b v le_rfl seg nat t (fun _ _ _ e => e),trees all go ?_⟩
  change All (R5ZTipDescent.Prior F x) (l.flatMap (R5ZTipDepth.scan A.code m n).tree)
  rw [← scan,calls];exact enter

theorem restore (a : Frames A F) (b : Frames B D) (v : Parent F h x)
    (pair : Pair F D F.Fin D.Fin (limit R S P) (limit S R Q) (J F h) (J D k))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (fit : Fits A B R S P x l) (enter : R5ZTipDescent.Entry F P x)
    (read : P.read x = some l)
    (mv : resolveTrees P.src P.dst (callback R S P) x (P.fuel x l) l = some (log,r))
    {key : Tip β → ℕ} (keys : Keys B key) :
    log.map Prod.fst = inner P x ∧
    (∀ u ∈ log, J F h u.1 ∧ limit R S P u.1 = some u.2) ∧
    LeavesAgree P.src P.dst l r ∧
    forest (code B key) P.src (pass B A (limit S R Q)) (fresh (P.src.headLeaves x))
      (P.fuel x l) r = some (log.map Prod.swap,l) := by
  obtain ⟨calls,go,p,u,i⟩ := record a b v pair.send nat fit enter read mv
  obtain ⟨ka,kb,src,dst,oa,_⟩ := fit.2.2.1
  have inv := (undo keys oa.separate (R5ZTipExtend.preserves pair.send) u
    (g:=pass B A (limit S R Q)) rfl (fun t z m => pair.undo t m.1 z m.2) (P.fuel x l)).2.1
  obtain ⟨j,k,r⟩ := receipts (l:=l) (fun t h => inv t (i t h)) go
  refine ⟨calls,k,?_,?_⟩
  · rw [src,dst];exact r
  rw [src] at j ⊢;exact j
end R5Z.Cantor.Queries.LiftRun.Frontier
