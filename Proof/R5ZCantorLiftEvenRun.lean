import R5ZCantorLiftEvenMove
/-! Original inputs, paired recursive traces and the exact list of requests. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
namespace R5Z.Cantor.Queries.LiftRun.Even
open R5ZTipStruct (resolveTrees)
open R5ZTipDepth (Machine inner)
open R5ZFullPairRank (Single)
open R5ZEvenBT (table weakTrees trees)
open R5ZRenameBT (least)
open BTBMS (Forest)
open Weak (Word)

section
variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
  {x : X} {y : Z} {l : Frontier.Trees X} {r : Frontier.Trees Z} {log : List (X × Z)} {n : ℕ}

theorem detail (a : A.stable x = true) (b : D.stable y = true) (i : P.read x = some l)
    (c : resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,R5ZTipDepth.run A D P n⟩
      x (P.fuel x l) l = some (log,r)) (w : P.write r = some y) :
    R5ZTipDepth.run A D P (n+1) x = some y ∧ inner P x = log.map Prod.fst := by
  constructor
  · change R5ZTipDepth.step A D P (R5ZTipDepth.run A D P n) x = _
    rw [R5ZTipDepth.step,step,if_pos a,R5ZTipDepth.resolve,i,Option.bind_some,c,Option.bind_some,w]
    simp [b]
  rw [inner,i]
  exact ((R5ZTipDepth.trace P.src P.dst (A.site.c.changeSmall D.site.c)
    (R5ZTipDepth.run A D P n) (R5ZTipDepth.run A D P n) _ _ l).log _ _ c).1.symm
end

variable {more : Reader} {k : ℕ}
structure Row (more : Reader) (k : ℕ) : Prop where
  native : Single (input k) (letter k)
  read : (yPort more).read (letter k) = some (weakTrees k)

theorem first (more : Reader) (p : Bool) : Row more p.toNat := ⟨source p,getY more p⟩

theorem Row.heads (h : Row more k) (n : ℕ) :
    R5ZTipDepth.run yRun bRun (send more) (n+2) (letter k) = some (R5ZEvenBT.head k) ∧
    R5ZTipDepth.run bRun yRun (back more) (n+2) (R5ZEvenBT.head k) = some (letter k) ∧
    inner (send more) (letter k) = List.replicate k [4] ∧
    inner (back more) (R5ZEvenBT.head k) = List.replicate k least := by
  have s : yRun.stable (letter k) = true := h.native.stable
  have u := (target k).stable
  have a := detail (P:=send more) (n:=n+1) s u h.read (moveY more k n) (putB k)
  have b := detail (P:=back more) (n:=n+1) u s (getB k) (moveB more k n) (weak_write k)
  exact ⟨a.1,b.1,by rw [a.2,List.map_replicate],by rw [b.2,List.map_replicate]⟩

theorem Row.both (h : Row more k) (n : ℕ) :
    toOrdinary more (n+2) (input k) = some (table k) ∧ toWeak more (n+2) (table k) = some (input k) :=
  Full.raw h.native (target k) (h.heads n).1 (h.heads n).2.1

theorem sample (more : Reader) (n : ℕ) :
    toOrdinary more (n+2) [1,2,4,8,13] = some (table 1) ∧
    toWeak more (n+2) (table 1) = some [1,2,4,8,13] := (first more true).both n
end R5Z.Cantor.Queries.LiftRun.Even
