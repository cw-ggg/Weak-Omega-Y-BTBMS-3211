import R5ZCantorLiftMix
/-! Two-sided graph for native terms with arbitrary mixtures of low and seed leaves. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun.Line
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Roots (raw)

abbrev AllowedY := Supported Codec.words LowOrSeedY
abbrev AllowedB := Supported Codec.forests LowOrSeedB

theorem fromWord (x : GeneratedExpr) (h : AllowedY (raw x)) :
    ∃ y : Cut, ordinaryOf (raw x) = some y.val.val ∧ weakOf y.val.val = some (raw x) ∧
      EqualRank (raw x) y.val.val ∧ AllowedB y.val.val := by
  obtain ⟨y,e,i,k,l⟩ := liftLeaves Codec.words_ok Codec.forests_ok
    (f:=R5ZStableSeeds.send readY) (g:=R5ZStableSeeds.back readB) (Q:=LowOrSeedB)
    (fun _ v p => by obtain ⟨_,⟨a,b,c⟩,t⟩ := left v p;exact ⟨_,a,b,c,t⟩) x h
  have f : ordinaryOf (raw x) = some y.val.val := by
    rw [ordinaryOf,Heads.fromY,checkY,if_pos ((Weak.valid_iff _).mpr ⟨x,rfl⟩)]
    exact e
  exact ⟨y,f,checked.mpr ⟨i,f⟩,⟨x,y,rfl,rfl,k⟩,l⟩

theorem fromForest (y : Cut) (h : AllowedB y.val.val) :
    ∃ x : GeneratedExpr, ordinaryOf (raw x) = some y.val.val ∧ weakOf y.val.val = some (raw x) ∧
      EqualRank (raw x) y.val.val ∧ AllowedY (raw x) := by
  obtain ⟨x,i,e,k,l⟩ := liftLeaves Codec.forests_ok Codec.words_ok
    (f:=R5ZStableSeeds.back readB) (g:=R5ZStableSeeds.send readY) (Q:=LowOrSeedY)
    (fun _ v p => by obtain ⟨_,⟨a,b,c⟩,t⟩ := right v p;exact ⟨_,b,a,c.symm,t⟩) y h
  have f : ordinaryOf (raw x) = some y.val.val := by
    rw [ordinaryOf,Heads.fromY,checkY,if_pos ((Weak.valid_iff _).mpr ⟨x,rfl⟩)]
    exact e
  exact ⟨x,f,checked.mpr ⟨i,f⟩,⟨x,y,rfl,rfl,k.symm⟩,l⟩

theorem graphY (x : Word) (y : Forest) (h : AllowedY x) :
    ordinaryOf x = some y ↔ EqualRank x y := by
  constructor
  · intro e
    have g := e
    unfold ordinaryOf Heads.fromY checkY at g
    split at g
    · next p =>
      obtain ⟨v,rfl⟩ := (Weak.valid_iff _).mp p
      obtain ⟨_,r,_,k,_⟩ := fromWord v h
      rw [Option.some.inj (e.symm.trans r)];exact k
    contradiction
  rintro ⟨v,w,rfl,rfl,j⟩
  obtain ⟨_,r,_,k,_⟩ := fromWord v h
  rw [(EqualRank.identify ⟨v,w,rfl,rfl,j⟩ k).mp rfl];exact r

theorem graphB (y : Cut) (x : Word) (h : AllowedB y.val.val) :
    weakOf y.val.val = some x ↔ EqualRank x y.val.val := by
  obtain ⟨_,_,r,k,_⟩ := fromForest y h
  rw [r,Option.some.injEq,eq_comm]
  exact ⟨fun i => i.symm ▸ k,fun a => (a.identify k).mpr rfl⟩

theorem ordered {x z : Word} {b d : Forest} (h : AllowedY x) (k : AllowedY z)
    (e : ordinaryOf x = some b) (i : ordinaryOf z = some d) : x < z ↔ b < d := by
  obtain ⟨a,p,rfl,rfl,j⟩ := (graphY _ _ h).mp e
  obtain ⟨v,q,rfl,rfl,l⟩ := (graphY _ _ k).mp i
  rw [← R5Global.less a v,← R5TriProbe.compare p q,j,l]
end R5Z.Cantor.Queries.LiftRun.Line
