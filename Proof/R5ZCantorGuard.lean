import R5ZCantorDirect
import R5ZConfirmed
/-! Exact precondition of the weak finiteIndex helper in arithmetic.cpp, lines 192–196. -/
set_option autoImplicit false
namespace R5Z.Cantor.Small
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization (generated_rank)
open OmegaY.PTO (rho)
open Ordinal hiding zero
open scoped Ordinal
open Weak (Word)
open Roots (raw)
open R5ZFan (finite)

def finiteIndex (w : Word) : Option ℕ :=
  if 3 ≤ w.length ∧ (w.drop 2).all (· == 4) then some (w.length - 3) else none

theorem actual (i : ℕ) : finiteIndex (weak i) = some i := by
  simp [finiteIndex,weak]

theorem prefix_iff {w : Word} {n : ℕ} :
    indexY w = some n ↔ w.take 2 = [1,2] ∧ finiteIndex w = some n := by
  rw [weak_iff]
  refine ⟨by rintro rfl;exact ⟨rfl,actual _⟩,?_⟩
  rintro ⟨h,e⟩
  unfold finiteIndex at e
  split at e
  · next g =>
      have b := Option.some.inj e
      have l : (w.drop 2).length = n+1 := by rw [List.length_drop];omega
      have u : ∀ i ∈ w.drop 2, i = 4 := by simpa [List.all_eq_true] using g.2
      have j : w.drop 2 = List.replicate (n+1) 4 := by
        rw [← l]
        generalize w.drop 2 = a at u ⊢
        clear h g b l
        induction a with
        | nil => rfl
        | cons x xs ih =>
          rw [List.length_cons,List.replicate_succ,← ih (fun _ k => u _ (List.mem_cons_of_mem _ k)),
            u x List.mem_cons_self]
      exact (List.take_append_drop 2 w).symm.trans (by rw [h,j];rfl)
  contradiction

theorem on_range {w : Word} (p : ω ^ Y.score w = Y.score w) (b : Y.score w < limit) :
    finiteIndex w = indexY w := by
  obtain ⟨z,e⟩ := (exactY p).mpr b
  obtain ⟨i,rfl,_⟩ := move_iff.mp e
  rw [actual,readY]

theorem ordinary_guard (x : Cut) : R5ZFan.finiteIndex x.val.val = indexB x.val.val := by
  apply Option.ext
  intro n
  rw [R5ZFan.index_iff,ordinary_iff]

/-- The weak helper is used with a finite-index invariant.
    Its suffix check alone can identify two different standard epsilon leaves. -/
theorem outside : (∃ x : GeneratedExpr, raw x = [1,3,4] ∧ ω ^ rho x = rho x ∧ limit ≤ rho x) ∧
    finiteIndex [1,3,4] = finiteIndex (weak 0) ∧ indexY [1,3,4] = none ∧
    ¬ R5Translator.EqualRank [1,3,4] (finite 0) := by
  obtain ⟨x,_,g,_,_⟩ := R5Z.Confirmed.row_42.2.2
  have e : x.val.val = [1,3,4] := g
  have no : Letter.NoTwo x.val := by
    constructor
    · change 1 < x.val.val.length
      rw [e];decide
    · rw [e];decide
    · rw [e];decide
  have h := (no.epsilon x.property).2
  rw [generated_rank x] at h
  have b : limit ≤ rho x := by
    by_contra! l
    obtain ⟨i,v⟩ := (range h).mpr l
    obtain ⟨y,u,r⟩ := nativeY i
    have same : y = x := Y.unique (r.trans v)
    rw [same] at u
    have p := congrArg (List.take 2) (g.symm.trans u)
    exact (by decide : ([1,3] : Word) ≠ [1,2]) p
  refine ⟨⟨x,g,h,b⟩,by decide,by decide,?_⟩
  rintro ⟨y,z,a,c,r⟩
  have same : y = x := Y.inject (a.trans g.symm)
  rw [same,← b_score z,c,scoreB] at r
  exact (not_lt_of_ge b) (r.symm ▸ (show score 0 < limit from (range (epsilon 0)).mp ⟨0,rfl⟩))

end R5Z.Cantor.Small
