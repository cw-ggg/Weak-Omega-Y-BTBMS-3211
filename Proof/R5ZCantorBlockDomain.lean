import R5ZCantorQueryPath
/-! Exact domains for the two concrete whole-zone alphabets in §3.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Queries
open Ordinal hiding zero
open scoped Ordinal
open Weak (Word)
open BTBMS (Forest)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
variable {α : Type} [LinearOrder α]

def ValidBlocks (q : Queries α) (supply : α → Prop) (ds : List α) :=
  ds ≠ [] ∧ (∀ d ∈ ds, supply d) ∧ ds.Pairwise (fun d e => e ≤ d) ∧
    ∀ x ∈ ds.flatMap q.support, q.blocks x < ds

structure Alphabet (q : Queries α) (N : Names α) (supply : α → Prop) (read : List α → α) : Prop where
  step : q.Step N
  back : ∀ x, Fixed N x → read (q.blocks x) = x
  lt : ∀ x y, Fixed N x → Fixed N y → (N.score x < N.score y ↔ q.blocks x < q.blocks y)
  image : ∀ ds, ValidBlocks q supply ds ↔ ∃ x, Fixed N x ∧ q.blocks x = ds

theorem word_fixed {x : Word} : Fixed Y x ↔
    ∃ s : OmegaY.Expansion.Dynamics.Expr, Letter.Epsilon s ∧ s.val = x := by
  constructor
  · intro h
    obtain ⟨a,rfl,g⟩ := Y.fixed h
    exact ⟨a.val,⟨a.property,by rw [OmegaY.Normalization.generated_rank a];exact g⟩,rfl⟩
  rintro ⟨s,h,rfl⟩
  let z : GeneratedExpr := ⟨s,h.1⟩
  rw [Fixed,y_score z,← OmegaY.Normalization.generated_rank z];exact h.2

theorem sorted (ds : List Word) : ds.Pairwise (fun d e => e ≤ d) ↔ Letter.Sorted ds := by
  have eq (d e : Word) : e ≤ d ↔ ¬Letter.Earlier d e := not_lt.symm
  exact ⟨fun h => h.imp (fun e => (eq _ _).mp e),fun h => h.imp (fun e => (eq _ _).mpr e)⟩

theorem words : weak.Alphabet Y R5ZYFirst.Native YRestore.restoreY := by
  refine ⟨weak_step,?_,?_,?_⟩
  · intro x v
    obtain ⟨s,h,rfl⟩ := word_fixed.mp v
    exact YRestore.readback h
  · intro x y k g
    obtain ⟨s,h,rfl⟩ := word_fixed.mp k
    obtain ⟨t,l,rfl⟩ := word_fixed.mp g
    let a : GeneratedExpr := ⟨s,h.1⟩
    let b : GeneratedExpr := ⟨t,l.1⟩
    rw [y_score a,y_score b,← OmegaY.Normalization.generated_rank a,← OmegaY.Normalization.generated_rank b]
    exact Letter.entry_rank h l (LetterRun.correct h) (LetterRun.correct l)
  intro ds
  rw [ValidBlocks,sorted]
  constructor
  · rintro ⟨n,v,o,g⟩
    have r : ∀ d ∈ ds, ∀ x, R5ZYZone.CnfLeaf d x → Letter.Before (LetterRun.entry x) ds := by
      intro d j x e
      have b := R5ZYFirst.native_iff.mp (v _ j)
      exact g x (List.mem_flatMap.mpr ⟨_,j,(R5ZZoneYRun.support_exact b).mpr ((R5ZYZone.cnf_iff b).mp e)⟩)
    obtain ⟨z,⟨h,t⟩,_⟩ := R5ZYFirst.image.mpr ⟨n,v,o,r⟩
    exact ⟨_,word_fixed.mpr ⟨_,h,rfl⟩,t⟩
  rintro ⟨x,v,rfl⟩
  obtain ⟨t,h,rfl⟩ := word_fixed.mp v
  obtain ⟨_,o,n,g⟩ := LetterRun.spec h
  refine ⟨n,fun _ j => R5ZYFirst.native_iff.mpr (R5ZYZone.member_internal g j),o,?_⟩
  intro y m
  obtain ⟨d,j,e⟩ := List.mem_flatMap.mp m
  exact (R5ZZoneYRun.support_descent h (LetterRun.correct h) j e).2.1

theorem forests : ordinary.Alphabet B R5ZSupportBT.Supplied R5ZSupportBT.joinLetters := by
  refine ⟨ordinary_step,?_,?_,?_⟩
  · intro x k
    obtain ⟨a,rfl,h⟩ := B.fixed k
    exact (R5ZSupportBT.epsilon_read (x:=a) h).2
  · intro x y k g
    obtain ⟨a,rfl,h⟩ := B.fixed k
    obtain ⟨b,rfl,t⟩ := B.fixed g
    rw [B.read,B.read]
    exact (R5ZFan.scan_rank ((R5ZFan.leaf_iff a).mpr h).1 ((R5ZFan.leaf_iff b).mpr t).1).symm
  intro ds
  constructor
  · rintro ⟨n,v,o,g⟩
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have t : R5ZBTMaterial.TableTest (d::ds) := by
        intro b j x k
        rw [← R5ZZoneBTRun.support_exact] at k
        exact g x (List.mem_flatMap.mpr ⟨_,j,k⟩)
      obtain ⟨a,e,h⟩ := R5ZBTFirst.ordinary_image.mpr ⟨o,v,t⟩
      exact ⟨a.val.val,by rw [Fixed,b_score a];exact (R5ZFan.leaf_iff a).mp e,h⟩
  rintro ⟨x,k,rfl⟩
  obtain ⟨a,rfl,h⟩ := B.fixed k
  have e := (R5ZFan.leaf_iff a).mpr h
  have m : R5ZSupportBT.Image (ordinary.blocks (B.raw a)) := ⟨a,e,rfl⟩
  have ne : ordinary.blocks (B.raw a) ≠ [] := (R5ZSupportBT.epsilon_read (x:=a) h).1
  generalize ordinary.blocks (B.raw a) = w at *
  cases w with
  | nil => contradiction
  | cons d ds =>
    obtain ⟨o,v,t⟩ := R5ZBTFirst.ordinary_image.mp m
    refine ⟨ne,v,o,fun x l => ?_⟩
    obtain ⟨j,b,c⟩ := List.mem_flatMap.mp l
    exact t j b x (by rw [← R5ZZoneBTRun.support_exact];exact c)

end R5Z.Cantor.Queries
