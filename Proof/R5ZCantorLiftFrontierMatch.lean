import R5ZCantorLiftFrontierPhysical
/-! A local extension of the two initial segments from independent readings.
    Both readings use only the previously paired heads. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipOrder (Same All forestLT)
open R5ZTipTails (PlainTree Represents)
open R5ZTipDepth (Machine limit liftY liftB crownY crownB)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {P : Machine Word Forest} {Q : Machine Forest Word}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}
  {U : Word → Prop} {V : Forest → Prop}

theorem left (j : yFace.Fin x) (e : Silent yRun bRun P x v l r)
    (h : All (PlainTree Y) l) (i : Represents yFace YBook.code x l) (w : Represents bFace BBook.code v r)
    (g : R5ZFrontBTGate.Provisional v)
    (f : Earlier bRun bFace V v → R5ZFrontBTGate.Deferred v ∧ R5ZFrontBTGate.Window v)
    (o : Prior yRun bRun P U x v l r) : LocalStep yRun bRun yFace bFace P U V x v l r :=
  assemble e (tracksY e h i w) (pendingB j g (tracksY e h i w) f) o

theorem right (j : bFace.Fin y) (e : Silent bRun yRun Q y u s t)
    (h : All (PlainTree B) s) (i : Represents bFace BBook.code y s) (w : Represents yFace YBook.code u t)
    (g : R5ZFrontGate.Shape u) (f : Earlier yRun yFace U u → R5ZRenameY.Visible u)
    (o : Prior bRun yRun Q V y u s t) : LocalStep bRun yRun bFace yFace Q V U y u s t :=
  assemble e (tracksB e h i w) (pendingY j g (tracksB e h i w) f) o

theorem crossing (e : Trace yRun bRun P x v l r) (d : Trace bRun yRun Q y u s t)
    (a : All (PlainTree Y) l) (b : All (PlainTree B) s)
    (i : Same (· < ·) (forestLT YBook.side) x u l t)
    (j : Same (· < ·) (forestLT BBook.side) v y r s) : Compared x u v y l t r s :=
  compare YBook BBook (limit yRun bRun P) i j (send (Q:=Q) YBook BBook rfl a e).1
    (send (Q:=P) BBook YBook rfl b d).2.1

theorem extend (a : Paired yRun bRun yFace bFace P Q U V)
    (h : First (yRun.Level yFace 0) U x) (k : First (bRun.Level bFace 0) V y)
    (i : LocalStep yRun bRun yFace bFace P U V x v l r)
    (j : LocalStep bRun yRun bFace yFace Q V U y u s t)
    (f : All (PlainTree Y) l) (g : All (PlainTree B) s)
    (c : Same (· < ·) (forestLT YBook.side) x u l t)
    (d : Same (· < ·) (forestLT BBook.side) v y r s) :
    u = x ∧ v = y ∧ Paired yRun bRun yFace bFace P Q (fun z => U z ∨ z=x) (fun z => V z ∨ z=y) ∧
      ∀ n, R5ZTipDepth.run yRun bRun P (n+1) x = some y ∧
        R5ZTipDepth.run bRun yRun Q (n+1) y = some x := by
  have l₁ := i.candidate liftY R5ZTipDescent.weak crownY a h
  have r₁ := j.candidate liftB R5ZTipDescent.ordinary crownB a.flip k
  have lt := (crossing i.trace j.trace f g c d).order
  have p := h.le (r₁.image Codec.forests_ok Codec.words_ok a.flip k)
  have q := k.le (l₁.image Codec.words_ok Codec.forests_ok a h)
  obtain rfl : u = x := le_antisymm (le_of_not_gt (mt lt.1.mp q.not_gt)) p
  obtain rfl : v = y := le_antisymm (le_of_not_gt (mt (swapOrder lt).mpr p.not_gt)) q
  refine ⟨rfl,rfl,a.add h k l₁.trial.sound r₁.trial.sound i.support j.support,fun n => ?_⟩
  exact ⟨(silent_of_plain YBook BBook rfl f i.trace).step (level_zero.mp h.live).2 n,
    (silent_of_plain BBook YBook rfl g j.trace).step (level_zero.mp k.live).2 n⟩
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
