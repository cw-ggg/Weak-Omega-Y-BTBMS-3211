import R5ZCantorLiftFrontierOpposed
import R5ZFrontBTWindowSource
import R5ZFrontBTReturn
import R5ZFrontYReturn
/-! The only requests on new proposals concern physical operations. Prior bounds,
    target support, first-head separation and mixed order follow from the readings. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book)
open R5ZTipDepth (Machine limit liftY liftB crownY crownB)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZFrontBound (Cut J)
open R5ZFrontTipRoom (Parent Views Fits)
open R5ZTipTails (Represents)
open R5ZTipExtend (Frames)
open Weak (Word)
open BTBMS (Forest)
variable {U : Word → Prop} {V : Forest → Prop} {P : Machine Word Forest} {Q : Machine Forest Word}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}

/-- One book need only fit the single forest. It can be replaced for comparisons. -/
structure Reading {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
    (R : LiftRun α) (S : LiftRun β) (F : Face α) (D : Face β) (N : Names α) (M : Names β)
    (P : Machine α β) (x : α) (y : β) (l : Trees α) (r : Trees β) : Prop where
  trace : Trace R S P x y l r
  src : Represents F P.src x l
  dst : Represents D P.dst y r
  fit : ∃ (A : Book α) (B : Book β), A.N = N ∧ B.N = M ∧ Frames A F ∧ Frames B D ∧ Fits A B R S P x l

def OutB (P : Machine Word Forest) (x : Word) (v : Forest) (r : Trees Forest) :=
  R5ZFrontBTGate.Provisional v ∧ R5ZFrontBTWindow.test v = true ∧
  R5ZFrontBTReturn.Assembly P x v r

def OutY (Q : Machine Forest Word) (y : Forest) (u : Word) :=
  ∃ w, R5ZFrontYReturn.Written w u ∧ R5ZFrontYReturn.Entries w (R5ZFrontYReturn.Requested Q y) ∧
    R5ZFrontYReturn.Retreat w

variable (o : Sight P Q U V)
include o

theorem Sight.forward (h : First (yRun.Level yFace 0) U x)
    (a : Reading yRun bRun yFace bFace Y B P x v l r) (z : OutB P x v r) :
    Candidate yRun bRun yFace bFace P U x v := by
  obtain ⟨_,d⟩ := getCut bRun V wellB
  have c : Cut yRun yFace U (some x) := h
  obtain ⟨pair,_,_,nat,_⟩ := segments o.pair c d
  have e := o.left x (.inr h)
  obtain ⟨A,D,na,nb,fa,fb,fit⟩ := a.fit
  rw [←na,←nb] at nat
  have w : Use A D yRun bRun yFace bFace P x v l r := ⟨fa,fb,fit,a.src,a.dst,e,a.trace⟩
  have t := (w.tracks (R5ZFrontTipRoom.first h) pair nat).1
  have after := o.afterY h a.trace
  have p := pendingB (V:=V) h.live.fin z.1 t (fun j =>
    ⟨R5ZFrontBTReturn.assembled o.pair h e a.trace z.2.2 z.1 t j,
      (R5ZFrontBTWindow.window_iff z.1.toShape).mpr z.2.1⟩)
  refine ⟨a.trace.trial liftY R5ZTipDescent.weak crownY h e,p.finish (p.separate ?_),t,after⟩
  intro b i
  obtain ⟨u,q,j,_⟩ := o.pair.back.out b i
  exact after u j b (o.pair.redo b i u q)

theorem Sight.backward (k : First (bRun.Level bFace 0) V y)
    (b : Reading bRun yRun bFace yFace B Y Q y u s t) (z : OutY Q y u) :
    Candidate bRun yRun bFace yFace Q V y u := by
  obtain ⟨_,c⟩ := getCut yRun U wellY
  have d : Cut bRun bFace V (some y) := k
  obtain ⟨pair,_,_,_,nat⟩ := segments o.pair c d
  have e := o.right y (.inr k)
  obtain ⟨D,A,nb,na,fb,fa,fit⟩ := b.fit
  rw [←na,←nb] at nat
  have w : Use D A bRun yRun bFace yFace Q y u s t := ⟨fb,fa,fit,b.src,b.dst,e,b.trace⟩
  have h := (w.tracks (R5ZFrontTipRoom.first k) pair.flip nat).1
  obtain ⟨_,written,entries,r⟩ := z
  have after := o.afterB k b.trace
  have p := R5ZFrontYReturn.pending_requested o.pair.flip k e h written entries r
  refine ⟨b.trace.trial liftB R5ZTipDescent.ordinary crownB k e,p.finish (p.separate ?_),h,after⟩
  intro a i
  obtain ⟨v,q,j,_⟩ := o.pair.send.out a i
  exact after v j a (o.pair.undo a i v q)
end R5Z.Cantor.Queries.LiftRun.Frontier
