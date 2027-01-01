import R5ZCantorLiftFrontierRecover
/-! One comparison suffices for the two prior bounds and for the meeting of
independently computed proposals. The two physical inputs are always real. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Same Book)
open R5ZTipDepth (Machine limit)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZFrontBound (Cut J)
open R5ZFrontTipRoom (Parent Views)
open Weak (Word)
open BTBMS (Forest)
variable {α : Type} [LinearOrder α] {A : LiftRun α} {F : Face α} {I : α → Prop}
  {a : α} {h : Option α}

def Active (A : LiftRun α) (F : Face α) (I : α → Prop) (a : α) :=
  I a ∨ First (A.Level F 0) I a

theorem Active.live (j : Active A F I a) (i : Initial (A.Level F 0) I) : A.Level F 0 a :=
  j.elim (fun g => i.mem g) (fun g => g.live)

theorem Active.parent [SizeOf α] (j : Active A F I a) (i : Initial (A.Level F 0) I)
    (c : Cut A F I h) : Parent F h a := by
  refine ⟨(j.live i).fin,?_⟩
  intro t w
  obtain rfl : h = some t := w
  have k : First (A.Level F 0) I t := c
  rcases j with l|l
  · exact (k.above i l).le
  exact le_of_not_gt fun e => k.fresh (l.earlier _ k.live e)

variable {U : Word → Prop} {V : Forest → Prop} {P : Machine Word Forest} {Q : Machine Forest Word}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}

/-- Only the two source heads are required to be active. -/
def Opposed (P : Machine Word Forest) (Q : Machine Forest Word)
    (U : Word → Prop) (V : Forest → Prop) :=
  ∀ x, Active yRun yFace U x → ∀ y, Active bRun bFace V y →
    First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y →
    ∀ u v l r s t, Trace yRun bRun P x v l r → Trace bRun yRun Q y u s t →
      Views P Q x u v y l t r s

structure Sight (P : Machine Word Forest) (Q : Machine Forest Word)
    (U : Word → Prop) (V : Forest → Prop) : Prop where
  pair : Paired yRun bRun yFace bFace P Q U V
  left : ∀ x, Active yRun yFace U x → R5ZTipDescent.Entry yFace P x
  right : ∀ y, Active bRun bFace V y → R5ZTipDescent.Entry bFace Q y
  see : Opposed P Q U V

variable (o : Sight P Q U V)
include o

theorem Sight.compare (i : Active yRun yFace U x) (j : Active bRun bFace V y)
    (e : First (yRun.Level yFace 0) U x ∨ First (bRun.Level bFace 0) V y)
    (a : Trace yRun bRun P x v l r) (b : Trace bRun yRun Q y u s t) :
    Same (· < ·) (· < ·) x u v y := by
  obtain ⟨_,c⟩ := getCut yRun U wellY
  obtain ⟨_,d⟩ := getCut bRun V wellB
  obtain ⟨_,_,e₁,e₂,f,g,fx,fy,src,dst⟩ := o.see _ i _ j e _ _ _ _ _ _ a b
  obtain ⟨pair,_,_,nat,rev⟩ := segments o.pair c d
  rw [←e₁,←e₂] at nat rev
  have m := R5ZFrontTipRoom.mixed f g pair nat rev (i.parent o.pair.left c)
    (j.parent o.pair.right d) (o.left _ i) (o.right _ j) a b fx fy
  exact ⟨src.1.trans (m.1.trans dst.1.symm),src.2.trans (m.2.trans dst.2.symm)⟩

theorem Sight.afterY (h : First (yRun.Level yFace 0) U x) (a : Trace yRun bRun P x v l r) :
    ∀ z, U z → ∀ b, limit yRun bRun P z = some b → b < v := by
  intro z i b e
  have m := (o.pair.send.result i e).1
  obtain ⟨_,_,w⟩ := Paired.old o.pair.flip m (o.pair.undo z i b e)
  exact (swapOrder (o.compare (.inr h) (.inl m) (.inl h) a w)).mp (h.above o.pair.left i)

theorem Sight.afterB (k : First (bRun.Level bFace 0) V y) (b : Trace bRun yRun Q y u s t) :
    ∀ z, V z → ∀ a, limit bRun yRun Q z = some a → a < u := by
  intro z i a e
  have m := (o.pair.back.result i e).1
  obtain ⟨_,_,w⟩ := Paired.old o.pair m (o.pair.redo z i a e)
  exact (o.compare (.inl m) (.inr k) (.inr k) w b).1.mpr (k.above o.pair.right i)
end R5Z.Cantor.Queries.LiftRun.Frontier
