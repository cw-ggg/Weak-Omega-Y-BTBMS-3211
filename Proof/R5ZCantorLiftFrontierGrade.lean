import R5ZCantorLiftFrontierStock
/-! An order test on the two physical readings. Even if a target is still
provisional, no test of its key or of its alphabet is required. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book All Same forestLT)
open R5ZTipStruct (Tip)
open R5ZTipDepth (Port forward backward limit)
open R5ZTipDescent (Entry)
open R5ZTipTails (Represents)
open R5ZTipExtend (Frames weak_frames regular_frames)
open R5ZFrontBook (regular Reads ReadTree Physical DistinctGrade setupY setupB extract)
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)

structure Source {X : Type} [LinearOrder X] [SizeOf X] (A : Book X) (x : X) (l : Trees X) : Prop where
  physical : Reads A x l
  grade : All (ReadTree A (DistinctGrade X)) l

variable {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}
local notation "P" => forward p q
local notation "Q" => backward q p

structure Inputs (p : Port Word) (q : Port Forest) (U : Word → Prop) (V : Forest → Prop) : Prop where
  keyY : p.key = Tip.k
  keyB : q.key = Tip.k
  enterY : ∀ a, Active yRun yFace U a → Entry yFace (forward p q) a
  enterB : ∀ b, Active bRun bFace V b → Entry bFace (backward q p) b
  readY : ∀ a, Active yRun yFace U a → ∀ f, p.read a = some f → Source (R5ZFrontBook.weak p) a f
  readB : ∀ b, Active bRun bFace V b → ∀ g, q.read b = some g → Source (regular q) b g

/-- Independent of the order and even of the keys of the combined pool. -/
def PhysicalOrder (p : Port Word) (q : Port Forest) (U : Word → Prop) (V : Forest → Prop) :=
  ∀ x, Active yRun yFace U x → ∀ y, Active bRun bFace V y →
    First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y →
    ∀ u v l r s t, Trace yRun bRun (forward p q) x v l r → Trace bRun yRun (backward q p) y u s t →
      Same (· < ·) (forestLT R5ZTipOrder.Y.weak) x u l t ∧
      Same (· < ·) (forestLT R5ZTipOrder.ordinary) v y r s

structure Graded (p : Port Word) (q : Port Forest) (U : Word → Prop) (V : Forest → Prop) : Prop
    extends Inputs p q U V where
  pair : Paired yRun bRun yFace bFace (forward p q) (backward q p) U V
  order : PhysicalOrder p q U V

variable (o : Graded p q U V)
include o

theorem Graded.compare (i : Active yRun yFace U x) (j : Active bRun bFace V y)
    (e : First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y)
    (a : Trace yRun bRun P x v l r) (b : Trace bRun yRun Q y u s t) :
    Same (· < ·) (· < ·) x u v y := by
  obtain ⟨_,c⟩ := getCut yRun U wellY
  obtain ⟨_,d⟩ := getCut bRun V wellB
  obtain ⟨src,dst⟩ := o.order _ i _ j e _ _ _ _ _ _ a b
  obtain ⟨pair,_,_,nat,rev⟩ := segments o.pair c d
  have px := i.parent o.pair.left c
  have py := j.parent o.pair.right d
  have ex := o.enterY _ i
  have ey := o.enterB _ j
  have vx := o.readY _ i _ a.read
  have vy := o.readB _ j _ b.read
  have f := extract (setupY p q) (regular_frames _ _ _) px pair.send ex a vx.physical
  have g := extract (setupB q p) (weak_frames _ _ _) py pair.back ey b vy.physical
  have m := R5ZFrontBook.mixed (setupY p q) (setupB q p) (weak_frames _ _ _) (regular_frames _ _ _)
    pair nat rev px py ex ey a b vx.physical vy.physical (f.fromRead o.keyY o.keyB vx.grade)
    (g.fromRead o.keyB o.keyY vy.grade)
  exact ⟨src.1.trans (m.1.trans dst.1.symm),src.2.trans (m.2.trans dst.2.symm)⟩
theorem Graded.afterY (h : First (yRun.Level yFace 0) U x) (a : Trace yRun bRun P x v l r) :
    ∀ z, U z → ∀ b, limit yRun bRun P z = some b → b < v := by
  intro z i b e
  have m := (o.pair.send.result i e).1
  obtain ⟨_,_,w⟩ := Paired.old o.pair.flip m (o.pair.undo z i b e)
  exact (swapOrder (o.compare (.inr h) (.inl m) (.inl h) a w)).mp (h.above o.pair.left i)

theorem Graded.afterB (k : First (bRun.Level bFace 0) V y) (b : Trace bRun yRun Q y u s t) :
    ∀ z, V z → ∀ a, limit bRun yRun Q z = some a → a < u := by
  intro z i a e
  have m := (o.pair.back.result i e).1
  obtain ⟨_,_,w⟩ := Paired.old o.pair m (o.pair.redo z i a e)
  exact (o.compare (.inl m) (.inr k) (.inr k) w b).1.mpr (k.above o.pair.right i)
end R5Z.Cantor.Queries.LiftRun.Frontier
