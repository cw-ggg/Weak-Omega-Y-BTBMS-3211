import R5ZCantorLiftEvenPort
/-! One complete recursive step evaluates every lowest even child. Each
sibling is called at the same budget and has its own log entry. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZTipStruct (resolveTrees fresh grows)
open R5ZTipDepth (run)
open R5ZStableScanY (yCodec bCodec evenTree two)
open R5ZEvenBT (trees weakTrees leaf)
open R5ZRenameBT (least)
open BTBMS (Forest)
open Weak (Word)
variable (more : Reader)

def stepY (n : ℕ) : R5ZTipStruct.Pass Word Forest :=
  ⟨Codec.words.changeSmall Codec.forests,R5ZTipDepth.run yRun bRun (send more) n⟩
def stepB (n : ℕ) : R5ZTipStruct.Pass Forest Word :=
  ⟨Codec.forests.changeSmall Codec.words,R5ZTipDepth.run bRun yRun (back more) n⟩

theorem moveY (k n : ℕ) :
    resolveTrees yCodec bCodec (stepY more (n+1)) (letter k)
      ((yPort more).fuel (letter k) (weakTrees k)) (weakTrees k) =
      some (List.replicate k ([4],least),trees k) := by
  let m := fresh (yCodec.headLeaves (letter k))
  have e := R5ZEvenBT.exchange yCodec bCodec (stepY more (n+1)) m k
      (x:=[]) (z:=.empty) (t:=evenTree) (u:=R5ZEvenBT.leaf two) (call:=([4],least)) rfl rfl
  exact (grows (a:=yCodec) (b:=bCodec) (f:=stepY more (n+1)) (m:=m)
    (le_max_right _ 4)).tree.batch _ _ e

theorem moveB (k n : ℕ) :
    resolveTrees bCodec yCodec (stepB more (n+1)) (R5ZEvenBT.head k)
      (bPort.fuel (R5ZEvenBT.head k) (trees k)) (trees k) =
      some (List.replicate k (least,[4]),weakTrees k) := by
  let m := fresh (bCodec.headLeaves (R5ZEvenBT.head k))
  have e := R5ZEvenBT.exchange bCodec yCodec (stepB more (n+1)) m k
      (x:=.empty) (z:=[]) (t:=R5ZEvenBT.leaf two) (u:=evenTree) (call:=(least,[4])) rfl rfl
  exact (grows (a:=bCodec) (b:=yCodec) (f:=stepB more (n+1)) (m:=m)
    (le_max_right _ 4)).tree.batch _ _ e
end R5Z.Cantor.Queries.LiftRun.Even
