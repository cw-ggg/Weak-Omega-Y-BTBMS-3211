import R5TriMarksEdges
import R5TriQuietBand
import R5TriCellsColumn
import R5TriAbsorbJump

/-! Propagation of the B widths and assembly of the geometry used for straight rows. -/
namespace R5TriMarks
open OmegaY YNext YNext.TreeBook R5TriFrame IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
open scoped Classical
noncomputable section
variable {F H : Frame} {c K x y : ℕ} {s t : Row} {k : Block} {M : Marks} {X : Diagram}
  (S : Segments F H c) (b : R5TriQuiet.Cut k K F X M c)
local notation "N" => build S k M

def RootWidth (S : Segments F H c) (k : Block) (M : Marks) :=
  ∀ ⦃s⦄, In F c s → width k (M.B c s) = growth S c s

def LowEdges (S : Segments F H c) (k : Block) (M : Marks) :=
  ∀ ⦃s t⦄, In F c s → M.A c s < k.P → S.child c s t →
    Qedge (out k) ((build S k M).prior H c t) ((build S k M).A c t) ∧
    Qedge (out k) ((build S k M).A c t) ((build S k M).B c t)

theorem parent_growth (l : c < y) (m : MaxIn F s x y) : growth S x s = growth S y s := by
  obtain ⟨_,_,a,d⟩ := S.orig.shape m.edge
  rw [growth_eq S a,growth_eq S d,pieces,pieces,S.parent_filter l m]

theorem no_growth (q : S.first x s = S.last x s) : growth S x s = 0 := by
  rw [growth,←q,index_first,Nat.mul_zero]

include S in
theorem leaves (l : x < c) : H.leaves x = F.leaves x := by
  ext t
  change In H x t ↔ In F x t
  constructor
  · intro a
    obtain ⟨s,e,h⟩ := S.cover a
    rwa [S.frozen l h]
  intro e
  have h := S.leaf e (S.start x _)
  rwa [S.frozen l (S.start x _)] at h

include b

theorem widthB (r : RootWidth S k M) (w : x < F.width) (e : In F x s) :
    width k (M.B x s) = growth S x s := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases lt_trichotomy x c with l|rfl|l
    · rw [no_growth S ((S.frozen l (S.start x s)).trans (S.frozen l (S.finish x s)).symm)]
      exact Exact.fixed_width b.block ((b.layout.below w (.inr e)).1.trans (b.early_boundary l))
    · exact r e
    have v := b.layout.leaf w e
    have lo := ((b.late w l).trans (b.layout.head w (.inl e))).trans v.pair.second.lt
    rcases S.orig.parent_cases s x with n|⟨y,m⟩
    · rw [no_growth S (S.singleton l n)]
      exact b.root_width w e n lo.le
    have hi := (b.layout.below w (.inr e)).1.trans (b.bound w)
    have eq := b.row (Nat.zero_lt_of_lt lo) hi
    have lineB := (v.parent _ m).2
    have scan := b.block.complex lo.le (b.room hi) (by rw [eq]; exact lineB.large)
    obtain ⟨a,_,d,_⟩ := S.orig.shape m.edge
    rw [Exact.pivot b.block scan,eq,lineB.pivot,ih y a (a.trans w) d,parent_growth S l m]

theorem highSpan (r : RootWidth S k M) (w : x < F.width) (e : In F x s)
    (lo : k.P ≤ M.A x s) : Span S k M x s := by
  have a := (b.layout.leaf w e).pair
  have hi := (b.layout.below w (.inr e)).1.trans (b.bound w)
  exact Span.high b.block lo (b.room hi) (b.edge a.first (a.second.lt.trans hi))
    (b.edge a.second hi) ((b.zero w).site (.inl e)) (widthB S b r w e)

theorem rootWidth
    (single : ∀ ⦃s⦄, In F c s → k.P ≤ M.A c s → S.last c s = s)
    (middle : ∀ ⦃s⦄, In F c s → M.A c s < k.P → width k (M.B c s) = growth S c s) :
    RootWidth S k M := by
  intro s e
  rcases lt_or_ge (M.A c s) k.P with l|l
  · exact middle e l
  rw [no_growth S ((S.root e).trans (single e l).symm)]
  have v := b.layout.leaf b.root e
  have lo := l.trans v.pair.second.lt.le
  rcases S.orig.parent_cases s c with n|⟨y,m⟩
  · exact b.root_width b.root e n lo
  have hi := (b.layout.below b.root (.inr e)).1.trans (b.bound b.root)
  have eq := b.row (Nat.zero_lt_of_lt v.pair.second.lt) hi
  have lineB := (v.parent _ m).2
  have scan := b.block.complex lo (b.room hi) (by rw [eq]; exact lineB.large)
  obtain ⟨a,_,d,_⟩ := S.orig.shape m.edge
  rw [Exact.pivot b.block scan,eq,lineB.pivot]
  exact Exact.fixed_width b.block
    ((b.layout.below (a.trans b.root) (.inr d)).1.trans (b.early_boundary a))

theorem earlyColumn (l : x < c) (v : x < H.width) : R5TriCells.Column S k M (N) x := by
  have w := l.trans b.root
  obtain ⟨a,d,_,_⟩ := frozen S k M l
  have map {s : Row} (e : Site F x s) : M.B x s < k.A :=
    (b.site_le w e).trans_lt (b.early_boundary l)
  have sub : X.dropLast <+: out k := b.pref.trans b.block.retained
  refine ⟨w,v,?_,?_,?_,?_,?_⟩
  · rw [d,b.block.old _ ((b.layout.below w (.inl rfl)).1.trans (b.early_boundary l))]
  · intro s e
    rw [a,S.frozen l (S.start x s),b.block.old _ ((b.layout.pair w e).second.lt.trans (map e))]
  · intro s e
    rw [d,S.frozen l (S.finish x s),b.block.old _ (map (.inl e))]
  · intro s e
    rw [R5TriFrame.Site,In,leaves S l,S.limit] at e
    have f := b.layout.pair w e
    have u := (f.second.lt.trans_le (b.site_le w e)).trans (b.bound w)
    unfold Marks.prior prev
    rw [a,d,leaves S l]
    exact (f.first.initial (List.dropLast_prefix X) (by rw [List.length_dropLast]; omega)).lift sub
  intro s e
  rw [In,leaves S l] at e
  have u := (b.layout.below w (.inr e)).1.trans (b.bound w)
  rw [a,d]
  exact ((b.layout.leaf w e).pair.second.initial (List.dropLast_prefix X)
    (by rw [List.length_dropLast]; omega)).lift sub

theorem leafEdges (r : RootWidth S k M) (low : LowEdges S k M)
    (w : x < F.width) (z : c ≤ x) (m : In H x t) :
    Qedge (out k) ((N).prior H x t) ((N).A x t) ∧ Qedge (out k) ((N).A x t) ((N).B x t) := by
  obtain ⟨s,e,h⟩ := S.cover m
  rcases lt_or_ge (M.A x s) k.P with l|l
  · rcases z.eq_or_lt with rfl|a
    · exact low e l h
    exact (l.asymm ((b.late w a).trans (b.layout.head w (.inl e)))).elim
  exact (highSpan S b r w e l).edges z w e h

theorem column (r : RootWidth S k M) (low : LowEdges S k M)
    (w : x < F.width) (v : x < H.width) : R5TriCells.Column S k M (N) x := by
  rcases lt_or_ge x c with l|z
  · exact earlyColumn S b l v
  refine ⟨w,v,head S k M z w,fun _ => site S k M z w,fun _ => last S k M z,?_,
    fun _ e => (leafEdges S b r low w z e).2⟩
  rintro t (e|rfl)
  · exact (leafEdges S b r low w z e).1
  obtain ⟨a,d,_⟩ := boundary S k M z w
  rw [a,d]
  have f := (b.layout.boundary w).pair
  exact b.copy_edge f.first (b.high w z) (f.second.lt.trans (b.bound w))
    ((b.zero w).site (.inr rfl))

end
end R5TriMarks
