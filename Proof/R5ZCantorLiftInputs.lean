import R5ZCantorLiftClimb
import R5ZTipTailsLift
/-! Before lowering, every finite tail and every old entry of an actual
    promotion is defined. Precisely the head calls can stop the transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace)
open Named (Books)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {H : α → Prop}

def Prepares (A : LiftRun α) (D : LiftRun β) (H : α → Prop) :=
  ∀ x, H x → ∀ b w, A.raise x = some (b,w) → ∀ f : α → Option β,
    (∃ out, A.transfer D f b w = some out) ↔ ∀ h, A.Calls b w h → ∃ t, f h = some t

theorem inputsY : yRun.Prepares bRun yFace.Fin := by
  intro x v b w e
  obtain ⟨_,_,_,_,a⟩ := R5ZRaisedY.stage v.1
  obtain ⟨_,i,_,_,g⟩ := R5ZTipTails.liftY v a (R5ZRaisedInsideY.internal a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans i))
  exact g

theorem inputsB : bRun.Prepares yRun bFace.Fin := by
  intro x v b w e
  obtain ⟨_,i,_,_,_,g⟩ := R5ZTipTails.liftB v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans i))
  exact g

theorem transfer_iff {b : Books α α} {w : List α} {c : Books β β} {u : List β}
    {f : α → Option β} : A.transfer D f b w = some (c,u) ↔
    b.old.mapM (A.site.c.moveSmall D.site.c) = some c.old ∧ b.high.mapM f = some c.high ∧
    w.mapM (A.finite D f) = some u := by
  cases c
  simp [transfer,Option.bind_eq_some_iff]

/-- The support of a head before promotion, with high names expanded. -/
def Uses (F : Face α) (x : α) (b : Books α α) :=
  ∀ z, z ∈ F.q.support x ↔ z ∈ b.old ∨ ∃ h ∈ b.high, z ∈ F.q.support h

theorem usesY {x : Word} {b : Books Word Word} {w : List Word}
    (v : yFace.real x) (e : yRun.raise x = some (b,w)) : Uses yFace x b := by
  obtain ⟨_,_,_,_,a⟩ := R5ZRaisedY.stage v
  obtain ⟨_,_,i,_⟩ := R5ZRaisedInsideY.result a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans i))
  exact fun _ => R5ZRaiseTagsY.support_book v

theorem usesB {x : Forest} {b : BBook} {w : List Forest}
    (v : bFace.real x) (e : bRun.raise x = some (b,w)) : Uses bFace x b := by
  obtain ⟨_,_,_,_,i,_⟩ := R5ZRaiseNativeBT.run v
  change upB x = some (b,w) at e
  rw [upB,i,Option.map_some] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact fun _ => R5ZRaiseTagsBT.support v.1
end R5Z.Cantor.Queries.LiftRun
