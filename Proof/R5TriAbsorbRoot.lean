import R5TriAbsorbForward

namespace YNext.TreeBook
open OmegaY
open Row (bump)
variable {F H : Frame} {c x y K l u d : ℕ} {a b s t r v : Row}

namespace Segments
variable (S : Segments F H c)

theorem retained (m : In F c s) : S.child c s s :=
  by simpa only [S.root m] using S.start c s

theorem root_select (m : In F c s) : S.child c s t ↔ In H c t ∧ Select F c t s := by
  constructor
  · intro h
    exact ⟨S.leaf m h,m,S.later h,fun _ n v => S.strict h (S.retained n) v⟩
  rintro ⟨n,e⟩
  obtain ⟨r,k,h⟩ := S.cover n
  have p : Select F c t r := ⟨k,S.later h,fun _ g v => S.strict h (S.retained g) v⟩
  exact p.unique e ▸ h

theorem root_interval (e : Adj F c s d) :
    S.child c s t ↔ In H c t ∧ s ≤ t ∧ t < bump s d := by
  rw [S.root_select e.leaf]
  refine ⟨fun h => ⟨h.1,h.2.le,?_⟩,fun h => ⟨h.1,e.leaf,h.2.1,e.blocked h.2.2⟩⟩
  rcases e.next with m|m
  · exact h.2.maximal _ m (Row.lt_bump _ _)
  have w := (S.root_select e.leaf).mpr h
  exact (S.strict w (S.start c _) (Row.lt_bump s d)).trans_eq (by rw [m,S.top])

include S
theorem root_arrow : H.arrow t x c ↔ F.arrow t x c := by
  constructor
  · intro e
    obtain ⟨s,_,h⟩ := S.cover (S.post.shape e).2.2.2
    obtain ⟨v,k⟩ := S.pull h e
    exact (S.frozen (S.post.shape e).1 k).symm ▸ v
  intro e
  have k := S.start x t
  rw [S.frozen (S.orig.shape e).1 k] at k
  exact (S.send e k).2

theorem root_max : MaxIn H t x c ↔ MaxIn F t x c :=
  MaxIn.congr fun _ => S.root_arrow

theorem root_no : NoIn H t c ↔ NoIn F t c := NoIn.congr fun _ => S.root_arrow

theorem root_extra (h : S.child c s t) (v : t ≠ s) : NoIn H t c := by
  intro x e
  have k := S.retained (S.orig.shape (S.root_arrow.mp e)).2.2.2
  exact (S.strict h k (lt_of_le_of_ne (S.later h) (Ne.symm v))).false

end Segments

namespace Align
variable (P : Align F H K c u b b)
include P

theorem segments : Nonempty (Segments F H c) := P.script.segments P.orig.toOrdered

/-- Formula (7), left of the cut. -/
theorem root_before (S : Segments F H c) (e : Adj F c s d) (q : s < b) :
    S.child c s t ↔ In F u t ∧ s ≤ t ∧ t < bump s d := by
  have p := e.stop (P.orig.shape P.edge).2.2.1 q
  rw [S.root_interval e]
  exact ⟨fun h => ⟨P.carries h.1 (h.2.2.le.trans p),h.2⟩,
    fun h => ⟨(P.data t).mpr (.inr ⟨h.1,h.2.2.le.trans p⟩),h.2⟩⟩

/-- Formula (7), including the cut itself. -/
theorem root_after (S : Segments F H c) (m : In F c s) (q : b ≤ s) :
    S.child c s t ↔ t = s := by
  refine ⟨fun h => ?_,by rintro rfl; exact S.retained m⟩
  obtain ⟨n,p⟩ := (S.root_select m).mp h
  rcases (P.data t).mp n with k|k
  · exact p.fixed k
  exact le_antisymm (k.2.trans q) p.le

end Align
end YNext.TreeBook
