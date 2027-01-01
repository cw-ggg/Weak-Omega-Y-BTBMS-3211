import R5ZZoneYRun
import R5ZZoneBTRun
import R5ZYFirst
import R5ZBTFirst
import R5ZRequests
/-! An upper bound on the depth of nested support queries, computed on the original alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
open Weak (Word)
open BTBMS (Forest)

structure Queries (α : Type) where
  blocks : α → List α
  support : α → List α
  weight : α → ℕ

namespace Queries
variable {α β : Type} {q : Queries α} {N : Names α} {x y : α}

def weak : Queries Word := ⟨LetterRun.entry,R5ZZoneYRun.supportLeaves,List.length⟩
def ordinary : Queries Forest := ⟨R5ZFan.scanLetters,R5ZZoneBTRun.supportLeaves,BTBMS.Scan.mu⟩

def calls (q : Queries α) (x : α) := (q.blocks x).flatMap q.support

def width (q : Queries α) (x : α) := ((q.blocks x).map q.weight).foldl max 0

theorem fold_le (xs : List ℕ) (i j : ℕ) : xs.foldl max i ≤ j ↔ i ≤ j ∧ ∀ u ∈ xs, u ≤ j := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,max_le_iff,List.forall_mem_cons,and_assoc]

theorem width_le (q : Queries α) (x : α) (n : ℕ) :
    q.width x ≤ n ↔ ∀ t ∈ q.blocks x, q.weight t ≤ n := by
  simp [width,fold_le]

def Fixed (N : Names α) (x : α) := ω ^ N.score x = N.score x

def Step (q : Queries α) (N : Names α) :=
  ∀ ⦃x⦄, Fixed N x → ∀ d ∈ q.blocks x, ∀ y ∈ q.support d,
    Fixed N y ∧ N.score y < N.score x ∧ 0 < q.weight d ∧ ∀ e ∈ q.blocks y, q.weight e < q.weight d

theorem weak_step : weak.Step Y := by
  intro x h d j y l
  obtain ⟨a,rfl,k⟩ := Y.fixed h
  have e : Letter.Epsilon a.val := ⟨a.property,by rw [OmegaY.Normalization.generated_rank a];exact k⟩
  obtain ⟨⟨z,rfl,v,t⟩,_,_,b⟩ := R5ZZoneYRun.support_descent e (LetterRun.correct e) j l
  let c : OmegaY.Expansion.Dynamics.GeneratedExpr := ⟨z,v.1⟩
  have k' := v.2
  rw [OmegaY.Normalization.generated_rank c] at k' t
  rw [OmegaY.Normalization.generated_rank a] at t
  have y : Y.score z.val = OmegaY.PTO.rho c := y_score c
  have g : 0 < d.length := by
    obtain ⟨w,rfl,_⟩ := (LetterRun.spec e).1 d j
    exact Nat.succ_pos _
  exact ⟨by rw [Fixed,y];exact k',by rw [y,Y.read];exact t,g,b⟩

theorem ordinary_step : ordinary.Step B := by
  intro x h d j y l
  obtain ⟨a,rfl,k⟩ := B.fixed h
  have s := (R5ZFan.leaf_iff a).mpr k
  have v : R5ZSupportBT.Supplied d := by
    change d ∈ R5ZFan.scanLetters a.val.val at j
    rw [R5ZFan.scan_letters ((R5ZFan.strong_raw _).mp s.1).1] at j
    exact R5ZSupportBT.supplied s.1 j
  change y ∈ R5ZZoneBTRun.supportLeaves d at l
  rw [R5ZZoneBTRun.support_exact] at l
  obtain ⟨c,rfl,e⟩ := R5ZBTZone.sound (R5ZBTMaterial.standard v) l
  have le := R5ZBTZone.atoms_mass v.1.1 l
  refine ⟨?_,?_,by change 0 < BTBMS.Scan.mu d;omega,?_⟩
  · rw [Fixed,b_score c];exact (R5ZFan.leaf_iff c).mp e
  · rw [b_score c,B.read];exact R5ZBTMaterial.actual_rank s j (y:=c) l
  exact fun _ m => (R5ZBTMaterial.descent v l m).2

theorem Step.descend (s : q.Step N) (h : Fixed N x) (m : y ∈ q.calls x) :
    Fixed N y ∧ N.score y < N.score x ∧ q.width y < q.width x := by
  obtain ⟨d,l,v⟩ := List.mem_flatMap.mp m
  obtain ⟨k,e,p,b⟩ := s h d l _ v
  have a := (q.width_le x (q.width x)).mp le_rfl _ l
  have t : q.width y ≤ q.weight d - 1 := (q.width_le _ _).mpr fun z r => by
    have f := b z r
    omega
  exact ⟨k,e,by omega⟩

end Queries
end R5Z.Cantor
