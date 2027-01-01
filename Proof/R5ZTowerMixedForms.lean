import R5ZTowerMixed
/-! 直接在成对的正规式上写出两个实际输入，并给出三族共存的无穷实例。 -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
open R5ZYLiftPosition (b)
open LiftRun.Tower (output equal_all)
open R5TriProbe (L)

variable {s : Sized Word} {t : Sized Forest}

theorem paired {a : Form Word} {d : Form Forest} (h : Across EqualRank a d) :
    val Y.score a = val B.score d := by
  induction h with
  | empty => rfl
  | entry k => exact scores k
  | join _ _ i j => rw [val_more,val_more,i,j]

theorem written (p : Normal Y.score s.term) (h : Across EqualRank s.term t.term) :
    Normal B.score t.term ∧ EqualRank (Direct.expand s) (BT.expand t) := by
  have inc : Increasing Y.score B.score EqualRank := by
    constructor
    · intro _ _ e;rw [scores e];exact id
    intro _ _ _ _ i j;rw [scores i,scores j]
  have q := h.lawful inc p
  obtain ⟨u,i,k⟩ := Direct.write s p
  obtain ⟨v,j,l⟩ := BT.output t q
  exact ⟨q,u,v,i.symm,j.symm,k.trans ((paired h).trans l.symm)⟩

theorem execute (p : Normal Y.score s.term) (h : Across EqualRank s.term t.term)
    (u : ∀ x ∈ leaves s.term, MixedY x) :
    let x := Direct.expand s
    let y := BT.expand t
    EqualRank x y ∧ AllowedY x ∧ AllowedB y ∧
    R5ZTowerTerm.decideY x = some y ∧ R5ZTowerTerm.decideBT y = some x ∧
    R5ZSelfTerm.decideY x = some y ∧ R5ZSelfTerm.decideBT y = some x := by
  have e := (written p h).2
  have v : AllowedY (Direct.expand s) := by
    change ∀ x ∈ leaves (Direct.cnf (Direct.expand s)).term, MixedY x
    rw [Direct.writeback s p];exact u
  obtain ⟨a,c,d,f⟩ := graphY v (BT.expand t)
  refine ⟨e,v,?_,a.mpr e,c.mpr e,d.mpr e,f.mpr e⟩
  obtain ⟨i,j,l,k,r⟩ := e
  rw [←l] at v
  obtain ⟨w,z,o⟩ := towerExact.fromWord i v
  rw [←k,(EqualRank.identify ⟨i,j,rfl,rfl,r⟩ z.2).mp rfl];exact o

def triple {α : Type} (a c d : α) : Sized α :=
  ⟨.more (.atom a) (.more (.atom c) (.atom d)),3,le_rfl⟩

noncomputable def word (n : ℕ) := triple [1,4] (b (n+1)) (Small.weak 0)
def forest (n : ℕ) := triple (L 1) (output (n+1)) (R5ZFan.finite 0)

theorem triple_normal (n : ℕ) : Normal Y.score (word n).term := by
  have p : Fixed Y [1,4] := R5ZStableSeeds.fixedY 1
  have q := (fixed_succ n).1
  have r := fixedY 0
  have i : Y.score (b (n+1)) ≤ Y.score [1,4] := by
    have f : Y.score [1,4] = OmegaY.PTO.rho (OmegaY.PTO.root 2) := y_score (OmegaY.PTO.root 2)
    rw [y_score (R5ZYLiftPosition.weak (n+1)),f,
      ← R5ZYLiftPosition.increasing.2.2.2]
    exact Ordinal.le_iSup _ (n+1)
  have j : Y.score (Small.weak 0) ≤ Y.score (b (n+1)) := by
    apply (Weak.leaf_order r q).mp
    refine le_trans ?_ (R5ZYLiftPosition.increasing.2.1.monotone (Nat.le_add_left 1 n))
    rw [R5ZYLiftPosition.small.2.2.2];decide
  refine .add (.leaf p) (.add (.leaf q) (.leaf r) (List.forall_mem_singleton.mpr j)
    (by simp)) ?_ (by simp)
  exact List.forall_mem_cons.mpr ⟨i,List.forall_mem_singleton.mpr (j.trans i)⟩

theorem triple_across (n : ℕ) : Across EqualRank (word n).term (forest n).term :=
  .join (.entry (R5Z.Scale.seed 1)) (.join (.entry (equal_all _)) (.entry (Small.paired 0)))

theorem triple_supported (n : ℕ) : ∀ x ∈ leaves (word n).term, MixedY x := by
  have h : AllowedY (Small.weak 0) := by
    obtain ⟨s,e,_⟩ := Y.fixed (fixedY 0)
    rw [←e];apply belowY;rw [e];decide
  have u : MixedY (Small.weak 0) := h _ (by rw [R5ZFullPairRank.atom Codec.words_ok (fixedY 0)];exact List.mem_cons_self)
  change ∀ x ∈ [[1,4],b (n+1),Small.weak 0], MixedY x
  exact List.forall_mem_cons.mpr ⟨.inl (.inr ⟨1,rfl⟩),List.forall_mem_cons.mpr
    ⟨.inr ⟨_,rfl⟩,List.forall_mem_singleton.mpr u⟩⟩

theorem triple_run (n : ℕ) :
    let x := Direct.expand (word n)
    let y := BT.expand (forest n)
    EqualRank x y ∧ AllowedY x ∧ AllowedB y ∧
    R5ZTowerTerm.decideY x = some y ∧ R5ZTowerTerm.decideBT y = some x ∧
    R5ZSelfTerm.decideY x = some y ∧ R5ZSelfTerm.decideBT y = some x :=
  execute (triple_normal n) (triple_across n) (triple_supported n)
end R5ZTowerMixed
