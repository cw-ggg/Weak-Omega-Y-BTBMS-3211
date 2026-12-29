import R5TriHorizStage
import R5TriQuietBand
import R5TriAbsorbSize
import R5TriMarksBase

namespace R5TriHoriz.Stage
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame OmegaY YNext.TreeBook
open R5TriMarks
open scoped Classical
variable {X : Diagram} {K l d m c : ℕ} {k : Block} {F : TreeBook.Frame} {M : Marks}
  {a s : Row} {w : ℕ → ℕ} (b : Stage X M F c a l d k) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (p : Push F K c a l)
include b L

theorem cut (T : Tails F X M (m+1) w) (p : Push F K c a l) : R5TriQuiet.Cut k K F X M c :=
  R5TriQuiet.Cut.horizontal b.grow.valid L b.pre T.terminal.1 p.source b.adj b.grow.first b.grow.pivot

theorem high (p : Push F K c a l) (e : In F c s) (lt : a < s) : k.P ≤ M.A c s := by
  rw [b.grow.pivot]
  rcases (b.adj.stop e lt).eq_or_lt with rfl|t
  · exact le_rfl
  have m := b.adj.next.resolve_right (t.trans (p.base.bounded p.source e)).ne
  exact ((L.leaf p.source m).pair.second.lt.trans (L.toSite p.source (.inl e) (.inr m) t).1).le

theorem low (p : Push F K c a l) (e : In F c s) (le : s ≤ a) : M.A c s < k.A := by
  rw [b.grow.first]
  rcases le.eq_or_lt with rfl|lt
  · exact (L.leaf p.source e).pair.second.lt
  exact (L.leaf p.source e).pair.second.lt.trans
    ((L.toSite p.source (.inl p.room.leaf) (.inr e) lt).1.trans (L.leaf p.source p.room.leaf).pair.second.lt)

theorem before (p : Push F K c a l) (e : In F c s) (lt : s < a) : M.B c s < k.A := by
  rw [b.grow.first]
  exact (L.toSite p.source (.inl p.room.leaf) (.inr e) lt).1.trans (L.leaf p.source p.room.leaf).pair.second.lt

omit L b in
theorem last_a (p : Push F K c a l) : p.segments.last c a = a.bump l := by
  change TreeBook.move F c a l c a = _
  rw [Push.act (Or.inl rfl),skip_at]

omit L b in
theorem last_other (p : Push F K c a l) (e : In F c s) (ne : s ≠ a) : p.segments.last c s = s :=
  p.source_fixed e ne

omit L b in
theorem growth_a (p : Push F K c a l) : growth p.segments c a = 2 := by
  rw [growth_eq p.segments p.room.leaf,pieces,p.growth p.room.leaf,if_pos ⟨Or.inl rfl,rfl⟩]

omit L b in
theorem growth_other (p : Push F K c a l) (e : In F c s) (ne : s ≠ a) :
    growth p.segments c s = 0 := by
  rw [growth_eq p.segments e,pieces,p.growth e,if_neg (fun h => ne h.2)]

theorem widthB (T : Tails F X M (m+1) w) (p : Push F K c a l) (e : In F c s) :
    width k (M.B c s) = growth p.segments c s := by
  rcases lt_trichotomy s a with lt|rfl|gt
  · rw [growth_other p e lt.ne]; exact Exact.fixed_width b.grow.valid (b.before L p e lt)
  · rw [growth_a]; exact b.grow.widthQ
  rw [growth_other p e gt.ne']
  have cut := b.cut L T p
  have lo := (b.high L p e gt).trans (L.leaf p.source e).pair.second.lt.le
  rcases L.frame.toOrdered.parent_cases s c with n|⟨x,parent⟩
  · exact cut.root_width p.source e n lo
  obtain ⟨lt,_,m₀,_⟩ := L.frame.shape parent.edge
  have pivot := ((L.leaf p.source e).parent x parent).2.pivot
  have hi := (L.below p.source (.inr e)).1.trans (cut.bound p.source)
  apply Exact.rate b.grow.valid lo (cut.room hi)
  right; left
  rw [cut.row (b.grow.valid.pos.trans_le lo) hi,pivot]
  exact (L.below (lt.trans p.source) (.inr m₀)).1.trans (cut.early_boundary lt)

#print axioms cut
#print axioms high
#print axioms low
#print axioms before
#print axioms last_a
#print axioms last_other
#print axioms growth_a
#print axioms growth_other
#print axioms widthB
end R5TriHoriz.Stage
