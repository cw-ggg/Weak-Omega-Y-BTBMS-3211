import R5TriGeomInterval
import R5TriAbsorbRoot
import R5TriMarksOrder

/-! Specialization to the finite tree. The middle uses the original target
column, including *all* leaves inserted by the Forward scan. -/
namespace R5TriGeom
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.TreeBook
open OmegaY R5TriFrame R5TriMarks
open scoped Classical
noncomputable section
variable {F H : Frame} {M : Marks} {K c u d : ℕ} {s t b : Row}
  {X : Diagram} {k : Block}
variable (P : Align F H K c u b b) (S : Segments F H c) (L : Layout K F X M)
include P

theorem prev_agree (q : t≤b) : prev H c t = prev F u t := by
  have e : (H.leaves c).filter (· < t) = (F.leaves u).filter (· < t) := by
    ext a
    rw [Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun ⟨m,l⟩ => ⟨P.carries m (l.le.trans q),l⟩,
      fun ⟨m,l⟩ => ⟨(P.data _).mpr (.inr ⟨m,l.le.trans q⟩),l⟩⟩
  unfold prev
  rw [e]

theorem prev_last (e : Adj F c s d) (q : s<b) :
    prev F u (Row.bump s d) = S.last c s := by
  have v := e.stop (P.orig.shape P.edge).2.2.1 q
  have m := e.next.resolve_right (v.trans_lt (P.orig.bounded P.old (P.orig.shape P.edge).2.2.1)).ne
  rw [←prev_agree P v,←S.root m,(S.next e).2,prev_bump (S.next e).1]

include L

theorem old_pairs (e : Adj F c s d) (q : s<b) :
    Pairs X (S.child c s) (M.A u) (M.B u) (index S c s) (S.first c s) (S.last c s) := by
  have uw := (P.orig.shape P.edge).2.1
  have data {t} (h : S.child c s t) := (P.root_before S e q).mp h
  refine ⟨index_first S c s,S.finish c s,fun _ h => (L.leaf uw (data h).1).pair.second,?_,?_⟩
  · intro t h
    by_cases z : t = S.first c s
    · exact .inl z
    obtain ⟨m,_,j⟩ := prev_inside S P.old e.leaf h z
    refine .inr ⟨_,m,j,?_⟩
    rw [prev_agree P ((data h).2.2.le.trans (e.stop (P.orig.shape P.edge).2.2.1 q))]
    exact (L.leaf uw (data h).1).pair.first
  intro t h
  rcases (S.bounds h).2.eq_or_lt with rfl|r
  · exact .refl
  have last := (data (S.finish c s)).1
  exact (L.toSite uw (.inl last) (.inr (data h).1) r).2.step (L.leaf uw last).pair.second

variable (h : AtBlock k) (first : k.m=0) (sub : X.dropLast <+: k.X.dropLast)
  (w : StraightA F M c u b k.C)
include h first sub w

theorem root_interval (m : In F c s) (q : s<b) :
    width k (M.A c s)=0 ∧ width k (M.B c s)=growth S c s ∧
    ∀ t, S.child c s t →
      let arc := pathAt (k.φ (M.A c s)) (inner (out k) (k.φ (M.A c s)) (k.φ (M.B c s)))
        (k.φ (M.B c s))
      arc (2*index S c s t)=M.A u t ∧ arc (2*index S c s t+1)=M.B u t := by
  obtain ⟨d,_,e⟩ := P.orig.follow P.old m
  have uw := (P.orig.shape P.edge).2.1
  have stop := e.stop (P.orig.shape P.edge).2.2.1 q
  have last := (P.root_before S e q).mp (S.finish c s)
  have room : M.B u (S.last c s)≤X.dropLast.length := by
    have u₁ := (L.toSite uw (.inl P.here) (.inr last.1) (last.2.2.trans_le stop)).1
    have u₂ := (L.leaf uw P.here).pair.first.bound
    rw [List.length_dropLast];omega
  have a := w.left s m q.le
  have v := w.right s m q
  have next := e.next.resolve_right (stop.trans_lt (P.orig.bounded P.old (P.orig.shape P.edge).2.2.1)).ne
  have z := w.left _ next stop
  rw [Marks.prior,Marks.prior,prev_bump e,prev_last P S e q] at z
  have pairs := old_pairs P S L e q
  have one := S.retained m
  have low := ((pairs.edge s one).lt.le.trans (pairs.along s one).le).trans room
  have old := (L.leaf uw (P.carries (P.kept m) q.le)).pair.first
  refine ⟨(middle_edge h first a v ((old.initial (List.dropLast_prefix X) low).lift sub)).1,?_⟩
  have v' : Cell k.C (M.A c s) (M.B c s) (M.A u (S.first c s)) := by
    rw [S.root m];exact v
  exact (pairs.retained (List.dropLast_prefix X) room).segment h first (sub.trans h.retained) v' z

end
end R5TriGeom
