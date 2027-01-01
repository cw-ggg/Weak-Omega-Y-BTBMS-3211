import R5ZCantorLiftCofinal
/-! Mixing arbitrary cofinal seed leaves and lower leaves in a single native term. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries.LiftRun.Line
open Weak (Word)
open BTBMS (Forest)
open R5TriProbe (L)
open R5ZSiteRun (SYplus SBplus plusY plusB plusLetters)
open R5ZStableSeeds (send_seed back_seed fixedY fixedB)
open R5Translator (EqualRank)

def LowOrSeedY (x : Word) := (∀ d ∈ weak.blocks x, SYplus d) ∨ ∃ k, x = [1,k+3]
def LowOrSeedB (y : Forest) := (∀ d ∈ Queries.ordinary.blocks y, SBplus d) ∨ ∃ k, y = L k

def Match (x : Word) (y : Forest) :=
  R5ZStableSeeds.send readY x = some y ∧ R5ZStableSeeds.back readB y = some x ∧
    Y.score x = B.score y

theorem left {x : Word} (v : Fixed Y x) (p : LowOrSeedY x) :
    ∃ y, Match x y ∧ LowOrSeedB y := by
  rcases p with h|⟨k,rfl⟩
  · obtain ⟨y,g,_,q,t,j⟩ := (plusLetters readY readB).cut_forward words forests plusY plusB v h
    exact ⟨y,⟨g,j,t⟩,Or.inl q⟩
  exact ⟨_,⟨send_seed (send (forward 0) k),back_seed (receive (backward 0) k),
    scores (R5Z.Scale.seed k)⟩,Or.inr ⟨k,rfl⟩⟩

theorem right {y : Forest} (v : Fixed B y) (p : LowOrSeedB y) :
    ∃ x, Match x y ∧ LowOrSeedY x := by
  rcases p with h|⟨k,rfl⟩
  · obtain ⟨x,g,_,q,t,j⟩ := (plusLetters readY readB).cut_backward words forests plusY plusB v h
    exact ⟨x,⟨j,g,t⟩,Or.inl q⟩
  exact ⟨_,⟨send_seed (send (forward 0) k),back_seed (receive (backward 0) k),
    scores (R5Z.Scale.seed k)⟩,Or.inr ⟨k,rfl⟩⟩

/-! Only membership of actual leaves matters. The two sets need not be initial. -/

def Supported {α : Type} (C : Codec α) (P : α → Prop) (x : α) :=
  ∀ z ∈ leaves (C.read x).term, P z

theorem liftLeaves {α β : Type} {N : Names α} {M : Names β} {C : Codec α} {D : Codec β}
    {f : α → Option β} {g : β → Option α} {P : α → Prop} {Q : β → Prop}
    (a : C.Correct N) (b : D.Correct M)
    (u : ∀ x, Fixed N x → P x → ∃ y, f x = some y ∧ g y = some x ∧ N.score x = M.score y ∧ Q y)
    (x : N.point) (h : Supported C P (N.raw x)) :
    ∃ y : M.point, C.move D f (N.raw x) = some (M.raw y) ∧ D.move C g (M.raw y) = some (N.raw x) ∧
      N.rank x = M.rank y ∧ Supported D Q (M.raw y) := by
  classical
  let e := fun z => if Fixed N z ∧ P z then f z else none
  have step : ∀ z t, e z = some t →
      f z = some t ∧ g t = some z ∧ N.score z = M.score t ∧ Q t := by
    intro z t v
    unfold e at v
    split at v
    · next l =>
      obtain ⟨s,i,j⟩ := u z l.1 l.2
      rw [Option.some.inj (v.symm.trans i)];exact ⟨i,j⟩
    contradiction
  obtain ⟨s,k⟩ := (accepts (s:=C.read (N.raw x)) (f:=e)).mpr (by
    intro z m
    have j := (supported (a.read x).1 z m).1
    obtain ⟨w,l,_⟩ := u z j (h z m)
    exact ⟨w,(if_pos (show Fixed N z ∧ P z from ⟨j,h z m⟩)).trans l⟩)
  obtain ⟨y,r,l,t⟩ := a.moved b (fun _ _ p => (step _ _ p).2.2.1)
    (a:=x) (f:=e) (Option.map_eq_some_iff.mpr ⟨s,k,rfl⟩)
  rw [←r] at t
  exact ⟨y,b.apply_move (t.sub fun _ _ p => (step _ _ p).1),
    a.apply_move (t.reverse.sub fun _ _ p => (step _ _ p).2.1),l.symm,fun _ m => by
      obtain ⟨_,_,p⟩ := t.reverse.each m;exact (step _ _ p).2.2.2⟩
end R5Z.Cantor.Queries.LiftRun.Line
