import R5ZTowerMixedAtom
/-! 双向等秩配对从实际回调提升到任意深度和重数的原生正规式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5Translator (EqualRank)
open R5ZSupportBT (Native)
open LiftRun.Line (Supported liftLeaves)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5Z.Roots (raw)

/-- 复查成功已经包含同一正向程序的成功。另列等秩以排除纯语法往返。 -/
def PairAt (g : Backward) (x : Word) (y : Forest) := g y = some x ∧ EqualRank x y

structure Leaves (g : Backward) (P : Word → Prop) (Q : Forest → Prop) : Prop where
  left : ∀ x, Fixed Y x → P x → ∃ y, PairAt g x y ∧ Q y
  right : ∀ y, Fixed B y → Q y → ∃ x, PairAt g x y ∧ P x

structure Exact (f : Forward) (g : Backward) (U : Word → Prop) (V : Forest → Prop) : Prop where
  fromWord : ∀ s : GeneratedExpr, U (raw s) → ∃ t : Cut, PairAt g (raw s) t.val.val ∧ V t.val.val
  fromForest : ∀ t : Cut, V t.val.val → ∃ s : GeneratedExpr, PairAt g (raw s) t.val.val ∧ U (raw s)
  valid : ∀ {x y}, f x = some y → Weak.valid x = true
  check : ∀ {x y}, g y = some x → f x = some y

variable {a f : Forward} {b g : Backward} {x : Word} {y : Forest}
    {P U : Word → Prop} {Q V : Forest → Prop}

theorem Runs.valid (r : Runs f g a b) (h : f x = some y) : Weak.valid x = true := by
  rw [r.forward,Heads.fromY,checkY] at h
  split at h
  · assumption
  contradiction

theorem PairAt.calls (r : Runs f g a b) (h : PairAt g x y) (p : Fixed Y x) :
    send a x = some y ∧ back b y = some x ∧ Y.score x = B.score y := by
  have e := scores h.2
  have q : Fixed B y := by rw [Fixed,←e];exact p
  obtain ⟨t,u,_⟩ := B.fixed q
  have k := h.1
  rw [r.backward _ ⟨t,u.symm⟩,callbacks p q] at k
  exact ⟨k.1,k.2,e⟩

theorem Runs.assemble (r : Runs f g a b) (s : GeneratedExpr) (t : Cut)
    (e : Codec.words.move Codec.forests (send a) (raw s) = some t.val.val)
    (i : Codec.forests.move Codec.words (back b) t.val.val = some (raw s))
    (k : Y.rank s = B.rank t) : PairAt g (raw s) t.val.val := by
  refine ⟨?_,s,t,rfl,rfl,k⟩
  rw [r.backward _ ⟨t,rfl⟩,Heads.fromBT,checked]
  refine ⟨i,?_⟩
  rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨s,rfl⟩)]
  exact e

theorem Leaves.lift (l : Leaves g P Q) (r : Runs f g a b) :
    Exact f g (Supported Codec.words P) (Supported Codec.forests Q) where
  fromWord s h := by
    obtain ⟨t,e,i,k,j⟩ := liftLeaves Codec.words_ok Codec.forests_ok
      (f:=send a) (g:=back b) (Q:=Q) (fun x p m => by
        obtain ⟨y,o,v⟩ := l.left x p m
        obtain ⟨u,w,z⟩ := o.calls r p
        exact ⟨y,u,w,z,v⟩) s h
    exact ⟨t,r.assemble s t e i k,j⟩
  fromForest t h := by
    obtain ⟨s,i,e,k,j⟩ := liftLeaves Codec.forests_ok Codec.words_ok
      (f:=back b) (g:=send a) (Q:=P) (fun y q m => by
        obtain ⟨x,o,v⟩ := l.right y q m
        have p : Fixed Y x := by rw [Fixed,scores o.2];exact q
        obtain ⟨u,w,z⟩ := o.calls r p
        exact ⟨x,w,u,z.symm,v⟩) t h
    exact ⟨s,r.assemble s t e i k.symm,j⟩
  valid := r.valid
  check := r.check

/-- 两边都只需给实际出现的叶提供一对整词证书。 -/
def CertifiedY (g : Backward) (x : Word) := ∃ y, PairAt g x y
def CertifiedB (g : Backward) (y : Forest) := ∃ x, PairAt g x y

theorem certified (r : Runs f g a b) :
    Exact f g (Supported Codec.words (CertifiedY g)) (Supported Codec.forests (CertifiedB g)) := by
  apply Leaves.lift _ r
  constructor
  · rintro x _ ⟨y,v⟩;exact ⟨y,v,x,v⟩
  rintro y _ ⟨x,v⟩;exact ⟨x,v,y,v⟩

end R5ZTowerMixed
