import R5TriAbsorbBranch

namespace YNext.TreeBook
open OmegaY
open Row (bump)
open scoped Classical
variable {F H : Frame} {c x y K d u l : ℕ} {s t a b : Row}

namespace Segments
variable (S : Segments F H c)

/-- An old maximal source left of the root forces an unchanged singleton.
    This is stronger than merely preserving the parent number. -/
theorem external (q : c < y) (m : MaxIn F s x y) (p : x < c) :
    S.child y s t ↔ t = s := by
  refine ⟨fun h => S.frozen p (S.parent q m h),?_⟩
  intro eq; subst t
  have h := S.start x s
  rw [S.frozen p h] at h
  exact (S.send m.edge h).1

theorem single_filter (m : In F y s) (q : S.first y s = S.last y s) :
    (H.leaves y).filter (S.child y s) = {S.last y s} := by
  ext t
  rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun h => le_antisymm (S.bounds h.2).2 (q.ge.trans (S.bounds h.2).1),?_⟩
  rintro rfl
  exact ⟨S.leaf m (S.finish y s),S.finish y s⟩

/-- Formula (6) at an arbitrary column, using only the old arrow and the
    partition at the root. -/
theorem branch_size (m : In F y s) :
    ((H.leaves y).filter (S.child y s)).card =
      if Branch F c s y then ((H.leaves c).filter (S.child c s)).card else 1 := by
  split
  next h =>
    rcases h with rfl|e
    · rfl
    apply congrArg Finset.card
    ext t
    rw [Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun h => ⟨S.leaf (S.orig.shape e).2.2.1 (S.shared le_rfl e h.2),
      S.shared le_rfl e h.2⟩,fun h => ⟨S.leaf m (S.send e h.2).1,(S.send e h.2).1⟩⟩
  next n =>
    have q := (S.off_branch n).mp (S.start y s)
    rw [S.single_filter m q,Finset.card_singleton]

end Segments

namespace Push
variable (p : Push F K c a l)
local notation "G" => extend F c a l

theorem pieces (m : In F y s) :
    ((G).leaves y).filter (p.segments.child y s) =
      if Branch F c a y ∧ s = a then {a,bump a l} else {move F c a l y s} := by
  ext t
  rw [Finset.mem_filter,and_iff_right_of_imp (show p.segments.child y s t → t ∈ (G).leaves y from p.segments.leaf m)]
  change child F c a l y s t ↔ _
  split
  next h =>
    obtain ⟨b,rfl⟩ := h
    rw [Finset.mem_insert,Finset.mem_singleton,child,act b,skip_at]
    simp only [b,true_and,or_comm]
  next h =>
    rw [Finset.mem_singleton,child]
    exact or_iff_left fun k => h ⟨k.1,k.2.1⟩

theorem growth (m : In F y s) :
    2 * ((((G).leaves y).filter (p.segments.child y s)).card - 1) =
      if Branch F c a y ∧ s = a then 2 else 0 := by
  rw [p.pieces m]
  split
  · rw [Finset.card_insert_of_notMem (by simpa using (Row.lt_bump a l).ne),
      Finset.card_singleton]
  · rw [Finset.card_singleton]

end Push

namespace Align
variable (P : Align F H K c u b b)
include P

theorem growth_before (S : Segments F H c) (e : Adj F c s d) (q : s < b) (m : In F y s) :
    2 * (((H.leaves y).filter (S.child y s)).card - 1) =
      if Branch F c s y then
        2 * (((F.leaves u).filter fun t => s ≤ t ∧ t < bump s d).card - 1)
      else 0 := by
  have root : (H.leaves c).filter (S.child c s) =
      (F.leaves u).filter fun t => s ≤ t ∧ t < bump s d := by
    ext t
    rw [Finset.mem_filter,and_iff_right_of_imp (show S.child c s t → t ∈ H.leaves c from S.leaf e.leaf),Finset.mem_filter]
    exact P.root_before S e q
  rw [S.branch_size m,root]
  split <;> rfl

end Align
end YNext.TreeBook
