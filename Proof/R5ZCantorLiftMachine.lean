import R5ZCantorLiftBridge
import R5ZTipDepth
/-! A finite-run criterion for the mutually nested head and tip computations.
    There is no assumption of termination outside the stable suborder. -/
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

structure AtStable (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) : Prop where
  out : ∀ x, F.Fin x → A.stable x = true → ∃ n y,
    R5ZTipDepth.run A D P n x = some y ∧ G.real y ∧ Tracks F G x y
  lt : ∀ x z, F.Fin x → A.stable x = true → F.Fin z → A.stable z = true → x < z →
    ∀ n m y t, R5ZTipDepth.run A D P n x = some y → R5ZTipDepth.run A D P m z = some t → y < t

def Rewinds (A : LiftRun α) (D : LiftRun β) (F : Face α) (P : Machine α β) (Q : Machine β α) :=
  ∀ x, F.Fin x → A.stable x = true → ∀ n y, R5ZTipDepth.run A D P n x = some y →
    ∃ m, R5ZTipDepth.run D A Q m y = some x

omit [LinearOrder α] [LinearOrder β] in
theorem limit_agree (a : A.Declines F.Fin) (P : Machine α β) (D : LiftRun β)
    {x : α} (h : F.Fin x) :
    R5ZTipDepth.limit A D P x = A.head D (R5ZTipDepth.limit A D P) x := by
  apply a.unique _ h
  intro z _
  have e := R5ZTipDepth.equation (A:=A) (D:=D) (P:=P) (x:=z)
  unfold R5ZTipDepth.step step at e
  rw [step]
  split
  · next p =>
    rw [if_pos p] at e
    rw [e]
    cases R5ZTipDepth.resolve A D P (R5ZTipDepth.limit A D P) z with
    | none => rfl
    | some y => simp
  · next p => rw [if_neg p] at e;exact e

theorem AtStable.segment {N : Names α} {M : Names β} (a : AtStable A D F G P)
    (c : F.c.Correct N) (d : G.c.Correct M) :
    Segment F G (A.Level F 0) (D.Level G 0) (R5ZTipDepth.limit A D P) := by
  constructor
  · intro x i
    obtain ⟨v,t⟩ := level_zero.mp i
    obtain ⟨n,y,e,l,m⟩ := a.out x v t
    have g := success.mpr ⟨n,e⟩
    refine ⟨y,g,level_zero.mpr ⟨⟨l,(R5ZTipTails.move_indices c d v.2 m).1⟩,?_⟩,m⟩
    rw [R5ZTipDepth.equation,R5ZTipDepth.step,step,if_pos t,Option.filter_eq_some_iff] at g
    exact g.2
  intro x i z j k y u e o
  obtain ⟨n,e'⟩ := success.mp e
  obtain ⟨m,o'⟩ := success.mp o
  exact a.lt x z i.fin (level_zero.mp i).2 j.fin (level_zero.mp j).2 k n m y u e' o'

omit [LinearOrder α] [LinearOrder β] in
theorem Rewinds.returns (a : A.Rewinds D F P Q) :
    Returns (A.Level F 0) (R5ZTipDepth.limit A D P) (R5ZTipDepth.limit D A Q) := by
  intro x i y e
  obtain ⟨n,t⟩ := success.mp e
  exact success.mpr (a x i.fin (level_zero.mp i).2 _ _ t)

theorem core_limit (a : A.Declines F.Fin)
    (k : F.Core G (A.head D (R5ZTipDepth.limit A D P))) : F.Core G (R5ZTipDepth.limit A D P) := by
  constructor
  · intro x v
    rw [limit_agree a P D v];exact k.out _ v
  intro x z v u l y t
  rw [limit_agree a P D v,limit_agree a P D u];exact k.strict x z v u l y t
end R5Z.Cantor.Queries.LiftRun
