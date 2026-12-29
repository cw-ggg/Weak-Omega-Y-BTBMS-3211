import R5TriAbsorbJump

namespace YNext.TreeBook
open OmegaY
open Row (bump)
variable {F H : Frame} {c x y K d u l : ℕ} {s t a b : Row}

namespace Segments
variable (S : Segments F H c)

/-- Splitting can only propagate from the original root via an old same-leaf
    edge. The proof follows the actual greatest parents, not the scan history. -/
theorem split_source (h : S.first y s ≠ S.last y s) : Branch F c s y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases lt_trichotomy y c with q|rfl|q
    · exact (h ((S.frozen q (S.start y s)).trans (S.frozen q (S.finish y s)).symm)).elim
    · exact .inl rfl
    rcases S.orig.parent_cases s y with n|⟨x,m⟩
    · exact (h (S.singleton q n)).elim
    have p : S.first x s ≠ S.last x s := by
      rw [S.first_eq m.edge,S.parent_last q m]; exact h
    rcases ih x (S.orig.shape m.edge).1 p with rfl|e
    · exact .inr m.edge
    exact .inr (S.orig.chain e m.edge)

theorem branch_child (h : Branch F c s y) : S.child y s t ↔ S.child c s t := by
  rcases h with rfl|e
  · exact Iff.rfl
  exact ⟨S.shared le_rfl e,fun k => (S.send e k).1⟩

theorem branch_ends (h : Branch F c s y) :
    S.first y s = S.first c s ∧ S.last y s = S.last c s := by
  refine ⟨?_,le_antisymm (S.bounds ((S.branch_child h).mp (S.finish y s))).2
    (S.bounds ((S.branch_child h).mpr (S.finish c s))).2⟩
  rcases h with rfl|e
  · rfl
  exact (S.first_eq e).symm

theorem split_iff : S.first y s ≠ S.last y s ↔
    Branch F c s y ∧ S.first c s ≠ S.last c s := by
  constructor
  · intro e
    have h := S.split_source e
    rw [(S.branch_ends h).1,(S.branch_ends h).2] at e
    exact ⟨h,e⟩
  rintro ⟨h,e⟩
  rw [(S.branch_ends h).1,(S.branch_ends h).2]; exact e

theorem off_branch (n : ¬Branch F c s y) : S.child y s t ↔ t = S.last y s := by
  have k : S.first y s = S.last y s := Classical.byContradiction fun h => n (S.split_source h)
  refine ⟨fun h => le_antisymm (S.bounds h).2 (k.ge.trans (S.bounds h).1),?_⟩
  rintro rfl; exact S.finish y s

/-- `F` and the old root interval determine every internal copy. -/
theorem internal_iff : (S.child y s t ∧ t ≠ S.first y s) ↔
    Branch F c s y ∧ S.child c s t ∧ t ≠ S.first c s := by
  constructor
  · rintro ⟨k,v⟩
    have p : S.first y s ≠ S.last y s := fun h =>
      v (le_antisymm ((S.bounds k).2.trans_eq h.symm) (S.bounds k).1)
    have b := S.split_source p
    exact ⟨b,(S.branch_child b).mp k,fun h => v (h.trans (S.branch_ends b).1.symm)⟩
  rintro ⟨b,k,v⟩
  exact ⟨(S.branch_child b).mpr k,fun h => v (h.trans (S.branch_ends b).1)⟩

end Segments

namespace Align
variable (P : Align F H K c u b b)
include P

theorem internal_before (S : Segments F H c) (e : Adj F c s d) (q : s < b) :
    (S.child y s t ∧ t ≠ S.first y s) ↔
      Branch F c s y ∧ In F u t ∧ s < t ∧ t < bump s d := by
  rw [S.internal_iff,P.root_before S e q,S.root e.leaf]
  exact ⟨fun h => ⟨h.1,h.2.1.1,lt_of_le_of_ne h.2.1.2.1 (Ne.symm h.2.2),h.2.1.2.2⟩,
    fun h => ⟨h.1,⟨h.2.1,h.2.2.1.le,h.2.2.2⟩,h.2.2.1.ne'⟩⟩

theorem single_after (S : Segments F H c) (m₀ : In F y s) (q : b ≤ s) : S.first y s = S.last y s := by
  by_contra n
  have r := S.split_iff.mp n
  have m : In F c s := by
    rcases r.1 with h|e
    · exact h.symm ▸ m₀
    exact (P.orig.shape e).2.2.1
  exact r.2 ((S.root m).trans ((P.root_after S m q).mp (S.finish c s)).symm)

end Align
end YNext.TreeBook
