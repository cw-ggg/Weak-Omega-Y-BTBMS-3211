import R5ZCantorLiftMachine
/-! The stable-only tests on finite computations are necessary and sufficient
    for the finite-head laws on the two full mathematical programs. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine success)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {P : Machine α β} {Q : Machine β α}

theorem stable_of_core (k : F.Core G (R5ZTipDepth.limit A D P)) : AtStable A D F G P where
  out x v _ := by
    obtain ⟨y,h,r,t⟩ := k.out _ v
    obtain ⟨n,e⟩ := success.mp h
    exact ⟨n,y,e,r,t⟩
  lt x z v _ u _ l n m y t h r := k.strict x z v u l y t (success.mpr ⟨n,h⟩) (success.mpr ⟨m,r⟩)

omit [LinearOrder α] [LinearOrder β] in
theorem rewinds_of_undo
    (a : F.Undo (R5ZTipDepth.limit A D P) (R5ZTipDepth.limit D A Q)) : A.Rewinds D F P Q :=
  fun _ v _ n _ h => success.mp (a _ v _ (success.mpr ⟨n,h⟩))

theorem undo_limit (a : A.Declines F.Fin) (d : D.Declines G.Fin)
    {N : Names α} {M : Names β} (b : F.c.Correct N) (c : G.c.Correct M)
    (k : F.Core G (R5ZTipDepth.limit A D P))
    (h : F.Undo (A.head D (R5ZTipDepth.limit A D P)) (D.head A (R5ZTipDepth.limit D A Q))) :
    F.Undo (R5ZTipDepth.limit A D P) (R5ZTipDepth.limit D A Q) := by
  intro x i y e
  obtain ⟨t,r,v,o⟩ := k.out x i
  have f := Option.some.inj (r.symm.trans e)
  subst y
  have j : G.Fin t := ⟨v,(R5ZTipTails.move_indices b c i.2 o).1⟩
  rw [limit_agree a P D i] at e
  rw [limit_agree d Q A j]
  exact h _ i _ e

variable (U : Machine Word Forest) (V : Machine Forest Word)

def Tests := AtStable yRun bRun yFace bFace U ∧ AtStable bRun yRun bFace yFace V ∧
    Rewinds yRun bRun yFace U V

theorem criterion : Tests U V ↔
    Heads.Laws (R5ZTipDepth.limit yRun bRun U) (R5ZTipDepth.limit bRun yRun V) := by
  constructor
  · rintro ⟨u,v,t⟩
    have k := laws (r:=R5ZTipDepth.limit yRun bRun U) (s:=R5ZTipDepth.limit bRun yRun V)
      ⟨u.segment Codec.words_ok Codec.forests_ok,v.segment Codec.forests_ok Codec.words_ok,t.returns⟩
    have a := core_limit weak_finite (P:=U) (D:=bRun) k.weak
    exact ⟨a,core_limit ordinary_finite (P:=V) (D:=yRun) k.ordinary,
      undo_limit weak_finite ordinary_finite Codec.words_ok Codec.forests_ok a k.back⟩
  intro h
  exact ⟨stable_of_core h.weak,stable_of_core h.ordinary,rewinds_of_undo h.back⟩

theorem finite_heads (t : Tests U V) :
    (∀ x, yFace.Fin x → ∃ n y, R5ZTipDepth.run yRun bRun U n x = some y ∧
      R5ZTipDepth.run bRun yRun V n y = some x) ∧
    (∀ y, bFace.Fin y → ∃ n x, R5ZTipDepth.run bRun yRun V n y = some x ∧
      R5ZTipDepth.run yRun bRun U n x = some y) := by
  have p := (criterion U V).mp t
  constructor
  · intro x i
    obtain ⟨y,e,_⟩ := p.weak.out _ i
    obtain ⟨n,h⟩ := success.mp e
    obtain ⟨m,g⟩ := success.mp (p.back x i y e)
    exact ⟨max n m,y,R5ZTipDepth.grow (le_max_left _ _) h,R5ZTipDepth.grow (le_max_right _ _) g⟩
  intro y j
  obtain ⟨x,e,_⟩ := p.ordinary.out _ j
  obtain ⟨n,h⟩ := success.mp e
  obtain ⟨m,g⟩ := success.mp (p.natural.2.2 y j x e)
  exact ⟨max n m,x,R5ZTipDepth.grow (le_max_left _ _) h,R5ZTipDepth.grow (le_max_right _ _) g⟩
end R5Z.Cantor.Queries.LiftRun
