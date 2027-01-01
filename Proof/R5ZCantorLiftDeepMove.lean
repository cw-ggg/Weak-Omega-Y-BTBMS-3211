import R5ZCantorLiftDeepPort
/-! The callback on the retained body has an exact budget, even after the
two ports have been extended. Every step preserves the actual call log. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 21000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZTipDepth (inner)
open R5ZTipStruct (resolveTrees fresh grows)
open R5ZStableScanY (yCodec bCodec)
open R5ZEvenBody (trees)
open R5Z.Cantor.Queries.LiftRun.Even (letter cost)
open Weak (Word)
open BTBMS (Forest)

theorem children (k m : ℕ) :
    R5ZTipDepth.run yRun bRun send m (letter k) = (if cost k ≤ m then some (R5ZEvenBT.head k) else none) ∧
    R5ZTipDepth.run bRun yRun back m (R5ZEvenBT.head k) = (if cost k ≤ m then some (letter k) else none) := by
  obtain ⟨a,b,h,j⟩ := (Even.all k).heads 0
  have i : Even.weakMachine.read (letter k) = some _ := (Even.all k).read
  have t : Even.ordinaryMachine.read (R5ZEvenBT.head k) = some _ := Even.getB k
  have u : inner send (letter k) = inner Even.weakMachine (letter k) := by
    rw [inner,inner,i,yExt.read _ _ i];rfl
  have v : inner back (R5ZEvenBT.head k) = inner Even.ordinaryMachine (R5ZEvenBT.head k) := by
    rw [inner,inner,t,bExt.read _ _ t];rfl
  exact ⟨Even.tight (k:=k) (Even.all k).native.stable (by rw [u,h,List.length_replicate])
    (yExt.run yRun bRun 2 _ _ a) m,
    Even.tight (k:=k) (Even.target k).stable (by rw [v,j,List.length_replicate])
    (bExt.run bRun yRun 2 _ _ b) m⟩

def stepY (m : ℕ) : R5ZTipStruct.Pass Word Forest :=
  ⟨Codec.words.changeSmall Codec.forests,R5ZTipDepth.run yRun bRun send m⟩
def stepB (m : ℕ) : R5ZTipStruct.Pass Forest Word :=
  ⟨Codec.forests.changeSmall Codec.words,R5ZTipDepth.run bRun yRun back m⟩

abbrev letterY := R5ZNestGrid.head
abbrev letterB := R5ZEvenBody.head
abbrev input (k : ℕ) := R5ZZoneYRun.fullHead (letterY k)

theorem moveY {k m : ℕ} (b : cost k ≤ m) :
    resolveTrees yCodec bCodec (stepY m) (letterY k) (send.fuel (letterY k) (weakTrees k)) (weakTrees k) =
      some ([(letter k,R5ZEvenBT.head k)],trees k) := by
  let i := fresh (yCodec.headLeaves (letterY k))
  have u : (stepY m).head (letter k) = some (R5ZEvenBT.head k) := (children k m).1.trans (if_pos b)
  have e := R5ZEvenBody.exchange (a:=yCodec) (c:=bCodec) (x:=[]) (z:=.empty) (f:=stepY m)
    rfl (compressed k i).1 u (R5ZEvenBody.compressed k i).2
  have l : 4 ≤ send.fuel (letterY k) (weakTrees k) := le_max_right _ _
  exact (grows (a:=yCodec) (b:=bCodec) (f:=stepY m) (m:=i) l).tree.batch _ _ e

theorem moveB {k m : ℕ} (b : cost k ≤ m) :
    resolveTrees bCodec yCodec (stepB m) (letterB k) (back.fuel (letterB k) (trees k)) (trees k) =
      some ([(R5ZEvenBT.head k,letter k)],weakTrees k) := by
  let i := fresh (bCodec.headLeaves (letterB k))
  have u : (stepB m).head (R5ZEvenBT.head k) = some (letter k) := (children k m).2.trans (if_pos b)
  have e := R5ZEvenBody.exchange (a:=bCodec) (c:=yCodec) (x:=.empty) (z:=[]) (f:=stepB m)
    rfl (R5ZEvenBody.compressed k i).1 u (compressed k i).2
  have l : 4 ≤ back.fuel (letterB k) (trees k) := le_max_right _ _
  exact (grows (a:=bCodec) (b:=yCodec) (f:=stepB m) (m:=i) l).tree.batch _ _ e
end R5Z.Cantor.Queries.LiftRun.Deep
