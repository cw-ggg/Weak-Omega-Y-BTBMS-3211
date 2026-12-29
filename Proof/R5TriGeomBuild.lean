import R5TriGeomRoot
import R5TriMarksBase

/-! Evaluation of the common mark construction in the borrowed middle. -/
namespace R5TriGeom
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.TreeBook
open OmegaY R5TriFrame R5TriMarks
noncomputable section
variable {F H : Frame} {M : Marks} {K c u : ℕ} {s t b : Row}
  {X : Diagram} {k : Block}
variable (P : Align F H K c u b b) (S : Segments F H c) (L : Layout K F X M)
  (h : AtBlock k) (first : k.m=0) (sub : X.dropLast <+: k.X.dropLast)
  (w : StraightA F M c u b k.C)
local notation "N" => build S k M
include P L h first sub w

theorem root_marks (m : In F u t) (q : t<b) :
    (N).A c t=M.A u t ∧ (N).B c t=M.B u t := by
  obtain ⟨s,e,a⟩ := S.cover ((P.data t).mpr (.inr ⟨m,q.le⟩))
  have l := (S.later a).trans_lt q
  have pair := (root_interval P S L h first sub w e l).2.2 t a
  rw [atA S k M le_rfl e a]
  refine ⟨pair.1,?_⟩
  by_cases eq : t = S.last c s
  · subst t
    rw [R5TriMarks.last S k M le_rfl e]
    obtain ⟨d,_,adj⟩ := P.orig.follow P.old e
    have stop := adj.stop (P.orig.shape P.edge).2.2.1 l
    have next := adj.next.resolve_right (stop.trans_lt (P.orig.bounded P.old (P.orig.shape P.edge).2.2.1)).ne
    have z := first_cell h first (w.left _ next stop)
    rwa [Marks.prior,Marks.prior,prev_bump adj,prev_last P S adj l] at z
  rw [atB S k M le_rfl e a eq]
  exact pair.2

theorem root_prior (m : In F u t) (q : t≤b) :
    (N).prior H c t=M.prior F u t := by
  rw [Marks.prior,Marks.prior,prev_agree P q]
  rcases prev_split F u t with e|⟨a,l⟩
  · have base : t=1 := by
      have bound := P.orig.positive (P.orig.shape P.edge).2.1 m
      rcases bound.eq_or_lt with eq|lt
      · exact eq.symm
      exact (Row.zero_lt_one.not_ge ((prev_ge (P.orig.first (P.orig.shape P.edge).2.1) lt).trans_eq e)).elim
    subst t
    have v := P.orig.first P.old
    have g := R5TriMarks.prior S k M le_rfl P.old 1
    rw [S.root v,first_cell h first (w.left 1 v q),Marks.prior,Marks.prior,prev_agree P q] at g
    exact g
  exact (root_marks P S L h first sub w a (l.trans_le q)).2

theorem root_edges (m : In F u t) (q : t<b) :
    Qedge (out k) ((N).prior H c t) ((N).A c t) ∧
    Qedge (out k) ((N).A c t) ((N).B c t) := by
  obtain ⟨a,z⟩ := root_marks P S L h first sub w m q
  rw [root_prior P S L h first sub w m q.le,a,z]
  have uw := (P.orig.shape P.edge).2.1
  have pair := (L.leaf uw m).pair
  have cap : M.B u t≤X.dropLast.length := by
    have l := (L.toSite uw (.inl P.here) (.inr m) q).1
    have bound := (L.leaf uw P.here).pair.first.bound
    rw [List.length_dropLast];omega
  have pre := sub.trans h.retained
  exact ⟨(pair.first.initial (List.dropLast_prefix X) (pair.second.lt.le.trans cap)).lift pre,
    (pair.second.initial (List.dropLast_prefix X) cap).lift pre⟩

omit L sub in
theorem root_splice : width k (M.A c b)=0 ∧ (N).prior H c b=M.prior F u b ∧
    Qedge (out k) (M.prior F u b) ((N).A c b) := by
  have m := (P.orig.shape P.edge).2.2.1
  have a := w.left _ m le_rfl
  have e := (Exact.control h).cell a
  have cut : k.P=M.A c b := w.pivot
  have lo := cut.le
  have hi : M.A c b<k.X.length := cut.symm.trans_lt h.room
  have z := Exact.old_width h lo hi (by rw [Block.row,e.father,cut];exact e.lt)
  have q := Exact.inserted_edge h lo hi e
  rw [z,first_cell h first a] at q
  have prior := R5TriMarks.prior S k M le_rfl P.old b
  rw [S.root m,first_cell h first a] at prior
  have mark := R5TriMarks.first S k M le_rfl m
  rw [S.root m] at mark
  rw [mark]
  exact ⟨z,prior,q.last⟩

end
end R5TriGeom
