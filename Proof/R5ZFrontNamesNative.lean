import R5ZFrontNames

/-! 原号稳定子序及全部有限名实头的初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontNames
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)
section
variable {α β : Type} [LinearOrder α] [LinearOrder β]
    {F : Face α} {G : Face β} {N : Names α} {M : Names β}
    {A : LiftRun α} {D : LiftRun β} {U : α → Prop} {V : β → Prop}
    {f : α → Option β} {g : β → Option α}
    (a : F.Model N) (b : G.Model M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
include a

theorem finite_dense {x u : α} (h : F.Fin x) (e : F.dense x = some u) :
    F.Fin x ↔ F.Fin u := by
  obtain ⟨_,r,p,_⟩ := R5ZHeadNatural.lower a h
  obtain rfl := Option.some.inj (r.symm.trans e)
  exact iff_of_true h p

theorem stable_dense (t : RenameRaised A F N) {x u : α} (h : F.Fin x) (e : F.dense x = some u) :
    A.Level F 0 x ↔ A.Level F 0 u := by
  have s := t.stable _ h _ (Reletter.indexed a.ready.toCorrect (a.law.valid _ h.1)) _ e
  rw [level_zero,level_zero,s,finite_dense a h e]

include b wf wg

theorem heads (c : Frontier.Pair F G F.Fin G.Fin f g U V) :
    NaturalOn F N G M U f ∧ NaturalOn G M F N V g :=
  both a b wf wg (fun h => h) (fun h => h) (finite_dense a) (finite_dense b) c

theorem stable (r : RenameRaised A F N) (s : RenameRaised D G M)
    (c : Frontier.Pair F G (A.Level F 0) (D.Level G 0) f g U V) :
    NaturalOn F N G M U f ∧ NaturalOn G M F N V g :=
  both a b wf wg (fun h => h.fin) (fun h => h.fin) (stable_dense a r) (stable_dense b s) c
end

variable {U : Word → Prop} {V : Forest → Prop} {f : Word → Option Forest} {g : Forest → Option Word}

/-- (11.7) 对任意已配原号初段成立，包括扩张后或取并后的初段。 -/
theorem native (c : Frontier.Pair yFace bFace (yRun.Level yFace 0) (bRun.Level bFace 0) f g U V) :
    NaturalOn yFace Y bFace B U f ∧ NaturalOn bFace B yFace Y V g :=
  stable rulesY.model rulesB.model wellY wellB rulesY.toRenameRaised rulesB.toRenameRaised c

theorem maximal (f : Word → Option Forest) (g : Forest → Option Word) :
    NaturalOn yFace Y bFace B
      (Frontier.Domain yFace bFace (yRun.Level yFace 0) (bRun.Level bFace 0) f g) f ∧
    NaturalOn bFace B yFace Y
      (Frontier.Domain bFace yFace (bRun.Level bFace 0) (yRun.Level yFace 0) g f) g :=
  native Frontier.maximal

/-- (11.8) 的实头初段若已配成，则同样得到自然性。 -/
theorem nativeHeads (c : Frontier.Pair yFace bFace yFace.Fin bFace.Fin f g U V) :
    NaturalOn yFace Y bFace B U f ∧ NaturalOn bFace B yFace Y V g :=
  heads rulesY.model rulesB.model wellY wellB c
end R5ZFrontNames
