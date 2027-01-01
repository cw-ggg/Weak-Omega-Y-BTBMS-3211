import R5ZCantorLiftFrontierGrade
import R5ZFrontRetreat
/-! The new endpoints can be issued on the basis of the actual local tests.
No common fixed comparison depth and no prior licence for the output are used. -/
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Port forward backward liftY liftB crownY crownB)
open R5ZTipExtend (weak_frames regular_frames)
open R5ZTipTails (Represents)
open R5ZFrontBook (regular setupY setupB)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZFrontBound (Cut)
open Weak (Word)
open BTBMS (Forest)

structure Direct {X Z : Type} [LinearOrder X] [LinearOrder Z]
    (R : LiftRun X) (S : LiftRun Z) (F : Face X) (G : Face Z) (P : R5ZTipDepth.Machine X Z)
    (x : X) (y : Z) (l : Trees X) (r : Trees Z) : Prop where
  trace : Trace R S P x y l r
  src : Represents F P.src x l
  dst : Represents G P.dst y r

variable {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}
local notation "P" => forward p q
local notation "Q" => backward q p

/-- The concrete BT dictionary supplies the unpacking property. -/
theorem layoutB (prov : R5ZFrontBTGate.Provisional v) (test : R5ZFrontBTWindow.test v = true)
    {j : Forest} (f : R5ZFrontBTReturn.Prepared v j)
    (a : R5ZFrontBTReturn.Layout v (forward p q).dst (R5ZFrontBTReturn.level P x) r 1 j.cols.tail) :
    OutB P x v r := ⟨prov,test,R5ZFrontBTReturn.covers q.key q.depth _,j,f,a⟩

theorem paymentsY {w} (f : R5ZFrontYReturn.Written w u)
    (j : R5ZFrontYReturn.Entries w (R5ZFrontYReturn.Requested Q y))
    (a : R5ZFrontRetreat.Payments w) : OutY Q y u :=
  ⟨w,f,j,R5ZFrontRetreat.retreat f a⟩

variable (o : Graded p q U V)
include o

theorem Graded.issueY (h : First (yRun.Level yFace 0) U x)
    (a : Direct yRun bRun yFace bFace P x v l r) (z : OutB P x v r) :
    Candidate yRun bRun yFace bFace P U x v := by
  obtain ⟨_,d⟩ := getCut bRun V wellB
  have c : Cut yRun yFace U (some x) := h
  obtain ⟨pair,_,_,nat,_⟩ := segments o.pair c d
  have e := o.enterY x (.inr h)
  have src := o.readY x (.inr h) _ a.trace.read
  have w : Material (R5ZFrontBook.weak p) yFace bFace P x v l r :=
    ⟨src.physical.1,src.grade,a.src,a.dst⟩
  have eq := w.agree (setupY p q) (weak_frames _ _ _) (regular_frames _ _ _)
    (R5ZFrontTipRoom.first h) pair nat e a.trace o.keyY o.keyB
  have t := (supportY a.src a.dst eq).1
  have after := o.afterY h a.trace
  have p := pendingB (V:=V) h.live.fin z.1 t (fun j =>
    ⟨R5ZFrontBTReturn.assembled o.pair h e a.trace z.2.2 z.1 t j,
      (R5ZFrontBTWindow.window_iff z.1.toShape).mpr z.2.1⟩)
  refine ⟨a.trace.trial liftY R5ZTipDescent.weak crownY h e,p.finish (p.separate ?_),t,after⟩
  intro b i
  obtain ⟨u,equ,j,_⟩ := o.pair.back.out b i
  exact after u j b (o.pair.redo b i u equ)

theorem Graded.issueB (k : First (bRun.Level bFace 0) V y)
    (b : Direct bRun yRun bFace yFace Q y u s t) (z : OutY Q y u) :
    Candidate bRun yRun bFace yFace Q V y u := by
  obtain ⟨_,c⟩ := getCut yRun U wellY
  have d : Cut bRun bFace V (some y) := k
  obtain ⟨pair,_,_,_,nat⟩ := segments o.pair c d
  have e := o.enterB y (.inr k)
  have src := o.readB y (.inr k) _ b.trace.read
  have w : Material (regular q) bFace yFace Q y u s t := ⟨src.physical.1,src.grade,b.src,b.dst⟩
  have eq := w.agree (setupB q p) (regular_frames _ _ _) (weak_frames _ _ _)
    (R5ZFrontTipRoom.first k) pair.flip nat e b.trace o.keyB o.keyY
  have h := (supportY b.dst b.src (fun i => (eq i).symm)).2
  obtain ⟨_,written,entries,r⟩ := z
  have after := o.afterB k b.trace
  have p := R5ZFrontYReturn.pending_requested o.pair.flip k e h written entries r
  refine ⟨b.trace.trial liftB R5ZTipDescent.ordinary crownB k e,p.finish (p.separate ?_),h,after⟩
  intro a i
  obtain ⟨v,eqv,j,_⟩ := o.pair.send.out a i
  exact after v j a (o.pair.undo a i v eqv)
end R5Z.Cantor.Queries.LiftRun.Frontier
