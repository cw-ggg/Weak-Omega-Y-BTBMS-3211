import R5ZQueryCutValue
/-! 两个既有检查器在所选标准输入初段上互逆且等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.Pair
open Weak (Word)
open BTBMS (Forest)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Roots (raw)
variable {S' : Word → Prop} {T' : Forest → Prop} {g : WeakMap} {j : OrdinaryMap}
variable (s : SupplyCut R5ZYFirst.Native S') (t : SupplyCut R5ZSupportBT.Supplied T')
  (p : Pair weak Y S' ordinary B T' g j)
include s t p

theorem cut_checkY (x : GeneratedExpr) (h : Restricted weak Codec.words S' (raw x)) :
    ∃ y : Cut, checkY g (raw x) = some y.val.val ∧ Restricted ordinary Codec.forests T' y.val.val ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ checkBT g j y.val.val = some (raw x) := by
  obtain ⟨y,e,v,i,o⟩ := p.cut_left words forests s t Codec.words_ok Codec.forests_ok x h
  have forward : checkY g (raw x) = some y.val.val := by
    rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨x,rfl⟩)]
    exact e
  exact ⟨y,forward,v,i,checked.mpr ⟨o,forward⟩⟩

theorem cut_checkBT (y : Cut) (h : Restricted ordinary Codec.forests T' y.val.val) :
    ∃ x : GeneratedExpr, checkBT g j y.val.val = some (raw x) ∧ Restricted weak Codec.words S' (raw x) ∧
      OmegaY.PTO.rho x = R5TriProbe.R y ∧ checkY g (raw x) = some y.val.val := by
  obtain ⟨x,e,v,i,o⟩ := p.cut_right words forests s t Codec.words_ok Codec.forests_ok y h
  have forward : checkY g (raw x) = some y.val.val := by
    rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨x,rfl⟩)]
    exact o
  exact ⟨x,checked.mpr ⟨e,forward⟩,v,i,forward⟩

theorem cut_graphY (x : GeneratedExpr) (h : Restricted weak Codec.words S' (raw x)) (y : Forest) :
    checkY g (raw x) = some y ↔ R5Translator.EqualRank (raw x) y := by
  obtain ⟨v,e,_,i,_⟩ := p.cut_checkY s t x h
  rw [e,Option.some.injEq]
  refine ⟨fun l => ⟨x,v,rfl,l,i⟩,?_⟩
  rintro ⟨z,w,l,rfl,k⟩
  obtain rfl := Y.inject (a₁:=z) (a₂:=x) l
  exact congrArg B.raw (B.unique (a₁:=v) (a₂:=w) (i.symm.trans k))

theorem cut_graphBT (y : Cut) (h : Restricted ordinary Codec.forests T' y.val.val) (x : Word) :
    checkBT g j y.val.val = some x ↔ R5Translator.EqualRank x y.val.val := by
  obtain ⟨v,e,_,i,_⟩ := p.cut_checkBT s t y h
  rw [e,Option.some.injEq]
  refine ⟨fun l => ⟨v,y,l,rfl,i⟩,?_⟩
  rintro ⟨z,w,rfl,l,k⟩
  obtain rfl := B.inject (a₁:=w) (a₂:=y) l
  exact congrArg Y.raw (Y.unique (a₁:=v) (a₂:=z) (i.trans k.symm))
end R5Z.Cantor.Queries.Pair
