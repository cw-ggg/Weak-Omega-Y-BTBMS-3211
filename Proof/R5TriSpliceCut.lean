import R5TriSpliceLow
import R5TriGeomInterval
import YNext.CarryPath

namespace R5TriSplice
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriGeom IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
noncomputable section
variable {F H : Frame} {M : Marks} {K c u x y d m : ℕ} {s t b : Row} {X Y : Diagram}
  {v : ℕ → ℕ} {k : Block}

/-- Changing or dropping only the last row preserves all marked columns
when the old work diagram still has at least two tails. -/
theorem retain (a : Layout K F X M) (w : Tails F X M (m+1) v) (pos : 1 ≤ m)
    (r : X.dropLast <+: Y) (p : IBLP.Path IBLP.D Y) : Layout K F Y M := by
  have eq : Kept X Y X.dropLast.length := ⟨r.length_le, fun _ i l =>
    (lineInitial r l i).trans (lineInitial (List.dropLast_prefix _) l i).symm⟩
  have first : M.B (F.width-1) F.limit < M.starA (F.width-1) := by
    rw [←w.base,←w.first]; exact (w.step _ w.pos).1
  have bound : M.starA (F.width-1) ≤ X.dropLast.length := by
    rw [←w.first,List.length_dropLast,←w.last]
    exact Nat.le_sub_one_of_lt ((w.along pos (Nat.le_succ _)).le.trans_lt (w.step m (Nat.lt_succ_self _)).1)
  apply eq.layout a p
  intro y l
  rcases (show y ≤ F.width-1 by omega).eq_or_lt with rfl|l
  · exact ⟨first,bound⟩
  have st := a.star (show y+1 < F.width by omega)
  have j : F.width-1 < F.width := by omega
  have z := (a.gap l j).1.trans ((a.below j (.inl rfl)).1.trans first)
  exact ⟨st.first.lt,(st.second.lt.trans z).le.trans bound⟩

structure Vertical (F H : Frame) (K c u : ℕ) (b : Row) (M : Marks) (k : Block) where
  align : Align F H K c u b b
  stage : AtBlock k
  first : k.m = 0
  table : Layout K F k.X M
  control : StraightA F M c u b k.C

namespace Vertical
variable (g : Vertical F H K c u b M k)
include g

theorem pivot : k.P = M.A c b := g.control.pivot

theorem start : k.A = M.B c 0 := g.control.head

theorem old_cut : M.A u b ≤ k.φ (M.A c b) := by
  rw [←g.pivot,g.stage.main_φ]
  have e := (g.table.leaf g.align.uw g.align.here).pair.first.bound
  have h := (show k.X.dropLast <+: k.Q from scanPrior ..).length_le
  rw [List.length_dropLast] at h
  omega

theorem prior (i : In F c s) (l : s ≤ b) : k.φ (M.prior F c s) = M.prior F u s :=
  first_cell g.stage g.first (g.control.left s i l)

theorem head : k.φ (M.B c 0) = M.B u 0 := by
  have h := g.prior (g.align.orig.first g.align.old) (g.align.orig.positive g.align.uw g.align.here)
  have e {y} (l : y < F.width) : prev F y 1 = 0 := by
    rcases prev_split F y 1 with a|⟨i,p⟩
    · exact a
    exact (p.not_ge (g.align.orig.positive l i)).elim
  rwa [Marks.prior,Marks.prior,e g.align.old,e g.align.uw] at h

theorem point (i : In F c s) (l : s < b) : k.φ (M.A c s) = M.A u s :=
  first_cell g.stage g.first (g.control.right s i l)

theorem pairB (i : Adj F c s d) (l : s < b) :
    k.φ (M.B c s) = M.prior F u (s.bump d) := by
  have e := (g.align.orig.shape g.align.edge).2.2.1
  have bnd := i.stop e l
  have m := i.next.resolve_right (bnd.trans_lt (g.align.orig.bounded g.align.old e)).ne
  have a := g.prior m bnd
  rwa [Marks.prior,prev_bump i] at a

theorem before_iff (i : In F c s) : M.A c s < k.P ↔ s < b := by
  have m := (g.align.orig.shape g.align.edge).2.2.1
  have e {s t} (j : In F c s) (l : In F c t) (q : s < t) : M.A c s < M.A c t :=
    (g.table.leaf g.align.old j).pair.second.lt.trans
      (g.table.toSite g.align.old (.inl l) (.inr j) q).1
  rw [g.pivot]
  refine ⟨fun l => ?_,e i m⟩
  rcases lt_trichotomy s b with p|rfl|p
  · exact p
  · exact (lt_irrefl _ l).elim
  exact (l.asymm (e m i p)).elim

theorem thin (i : In F c s) (l : M.A c s < k.P) : width k (M.A c s) = 0 := by
  have p := (g.before_iff i).mp l
  have v := (g.align.orig.shape (g.align.orig.lower g.align.edge i p.le)).2.2.2
  have e := (g.table.leaf g.align.uw v).pair
  exact (middle_edge g.stage g.first (g.control.left s i p.le) (g.control.right s i p)
    (e.first.initial (List.dropLast_prefix _) (by
      rw [List.length_dropLast]
      exact Nat.le_sub_one_of_lt (e.second.lt.trans_le e.second.bound)))).1

theorem after (l : c < y) (j : y < F.width) : k.P < M.B y 0 := by
  rw [g.pivot]
  have m := (g.align.orig.shape g.align.edge).2.2.1
  exact (g.table.leaf g.align.old m).pair.second.lt.trans
    ((g.table.below g.align.old (.inr m)).1.trans (g.table.earlier l j))

theorem gap (l : x < y) (j : y < F.width) (v : c < y) :
    k.φ (M.starB x) < k.φ (M.B y 0) ∧ Under (out k) (k.φ (M.starB x)) (k.φ (M.B y 0)) := by
  obtain ⟨a,z⟩ := g.table.gap l j
  have p := g.after v j
  have endAt := (g.table.below j (.inl rfl)).1.trans_le (g.table.boundary j).pair.second.bound
  have q : CanSend k.C (M.B y 0) := fun _ h => (h.asymm p).elim
  exact ⟨g.stage.toSetUp.strict (Exact.can g.stage z q) q a,Exact.high g.stage z endAt p.le⟩

theorem across (j : y < F.width) (l : c < y) :
    M.B u 0 < k.φ (M.B y 0) ∧ Under (out k) (M.B u 0) (k.φ (M.B y 0)) := by
  rw [←g.head]
  have st := g.table.star (show c+1 < F.width by omega)
  have e := g.table.below g.align.old (.inl rfl)
  have p := g.table.gap l j
  have a := ((e.2.step st.first).step st.second).trans p.2
  have h := g.after l j
  have q : CanSend k.C (M.B y 0) := fun _ i => (i.asymm h).elim
  have r := (g.table.below j (.inl rfl)).1.trans_le (g.table.boundary j).pair.second.bound
  exact ⟨g.stage.toSetUp.strict (Exact.can g.stage a q) q
    (e.1.trans (st.first.lt.trans (st.second.lt.trans p.1))),Exact.high g.stage a r h.le⟩

end Vertical
end
end R5TriSplice
