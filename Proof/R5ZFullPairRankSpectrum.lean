import R5ZFullPairRankPosition
/-! 可证良序的覆盖判据。只涉及几何序、声明的算术关系与实际标准森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullPairRank.Height
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO (geomComparator geomOrder geom_exact seedRank)
open R5WReselectReview (Cut)
open R5WEqualityWindow (pred)
open R5TriProbe (R)
open R5ZYLiftPosition (weak b)
open R5PointAnchor (child)
open Ordinal
noncomputable section

def relation (Q : Declared.Order) (x y : {i // Descent.inside OneY.PairPTO.ACA.standard Q.dom i}) :=
  OneY.PairPTO.ACA.standard Q.rel x.val y.val

def Covered (n : ℕ) (x : Cut) := ∃ Q : Declared.Order,
  proves (plus (n+1)) Q ∧ Nonempty (pred x.val ↪r relation Q)

theorem covered (n : ℕ) (x : Cut) : Covered n x ↔ R x < seedRank (n+2) := by
  letI := R5TriProbe.order x
  constructor
  · rintro ⟨Q,p,h⟩
    letI : IsWellOrder _ (relation Q) := Q.wo
    exact (show R x ≤ Q.otp from (type_le_iff' (s:=relation Q)).mpr h).trans_lt (global_strict (Nat.succ_pos _) p)
  intro t
  by_contra g
  apply t.not_ge
  rw [←(integer_points (Nat.succ_pos n)).2]
  apply pto_le
  intro Q h
  letI : IsWellOrder _ (relation Q) := Q.wo
  exact le_of_not_gt fun l => g ⟨Q,h,type_le_iff'.mp l.le⟩

theorem forward (n : ℕ) (x : Cut) : Nonempty (geomComparator (n+1) ↪r pred x.val) ↔
    seedRank (n+2) ≤ R x := by
  letI := R5TriProbe.order x
  letI := geomOrder (Nat.succ_pos n)
  rw [←geom_exact (Nat.succ_pos n)]
  exact type_le_iff'.symm

theorem reverse (n k : ℕ) (p : Bool) : (∀ i, Covered n (child (dst k p) i)) ↔
    R (dst k p) ≤ seedRank (n+2) := by
  simp only [covered]
  constructor
  · intro h;rw [R5PointAnchor.rank_limit (live k p)]
    exact Ordinal.iSup_le fun i => (h i).le
  intro t i;exact (R5PointAnchor.smaller (live k p).ne i).trans_le t

theorem boundary (n k : ℕ) (p : Bool) : R5Translator.EqualRank (b (n+1)) (target k p) ↔
    ¬ Covered n (dst k p) ∧ ∀ i, Covered n (child (dst k p) i) := by
  rw [eq_iff (s:=weak (n+1)) rfl (raw k p),position,covered,not_lt,reverse,le_antisymm_iff]

theorem pair_test (k : ℕ) : R5Translator.EqualRank (b (k+2)) (target k true) ↔
    Nonempty (geomComparator (k+2) ↪r pred (dst k true).val) ∧
    ∀ i, Covered (k+1) (child (dst k true) i) := by
  rw [diagonal_iff,forward,reverse,le_antisymm_iff]

theorem ten : R5Translator.EqualRank [1,3,10] (target 0 true) ↔
    Nonempty (geomComparator 2 ↪r pred (dst 0 true).val) ∧
    ∀ i, Covered 1 (child (dst 0 true) i) := by
  rw [←R5ZYLiftPosition.second.2];exact pair_test 0
end
end R5ZFullPairRank.Height
