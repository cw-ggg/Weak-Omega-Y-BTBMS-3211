import R5ZYZoneCompare
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- At a noninitial position the actual support comparison is exactly the strict test. -/
theorem later_strict (k : Internal w) (h : RunSupport w t) (u : Strong s) (q : Relative s)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c) :
    Strict (bs ++ [w]) ↔ t.val ≤ s.val := by
  rw [←later_test k h u q f l]
  refine ⟨?_,strict_of_admissible⟩
  intro y
  have g := close_code u q f
  have m : Sorted (bs ++ [w]) := List.pairwise_append.mpr ⟨g.2.1,List.pairwise_singleton _ _,by
    intro c a z b;rw [List.mem_singleton.mp b];exact (l c a).not_gt⟩
  have p : ∀ c ∈ bs ++ [w], Permitted c := by
    intro c a;rcases List.mem_append.mp a with z|z
    · exact ⟨_,g,z⟩
    rw [List.mem_singleton.mp z];exact domain.mpr k
  exact grow p m ((max_test p m).mpr y) (cs:=bs) (rest:=[w]) rfl g

/-- Compute the comparison using the maximum of actual zone material alone. -/
theorem later_material (k : Internal w) (h : RunSupport w t) (u : Strong s) (q : Relative s)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c) :
    ∃ v cs, v.val = best w [1,2] ∧ Code v cs ∧ IsGreatest {a | ActualCut w a} (above w cs) ∧
      (above w cs ≤ bs ↔ t.val ≤ s.val) := by
  obtain ⟨v,cs,e,z,m⟩ := maximum_actual (domain.mpr k)
  exact ⟨_,_,e,z,m,later_max k h u q f l m⟩

end R5ZYZone
