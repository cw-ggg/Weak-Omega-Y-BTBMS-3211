import R5TriAbsorbJump
import R5TriQuietBand
import R5TriMarksEdges

/-! The only special geometry is at the root before the cut. -/
namespace R5TriLayout
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
open R5TriMarks (build growth)
variable {F H : Frame} {c x y K : ℕ} {k : Block} {M : Marks} {X : Diagram} {s t : Row}
  {S : Segments F H c}

structure Root (S : Segments F H c) (k : Block) (K : ℕ) (X : Diagram) (M : Marks) : Prop where
  cut : R5TriQuiet.Cut k K F X M c
  sound : Sound H K
  size : H.width = F.width
  single : ∀ ⦃s⦄, In F c s → k.P ≤ M.A c s → S.last c s = s
  middle : ∀ ⦃s⦄, In F c s → M.A c s < k.P → width k (M.B c s) = growth S c s
  edges : ∀ ⦃s t⦄, In F c s → M.A c s < k.P → S.child c s t →
    Qedge (out k) ((build S k M).prior H c t) ((build S k M).A c t) ∧
    Qedge (out k) ((build S k M).A c t) ((build S k M).B c t)

namespace Root
variable (r : Root S k K X M)
include r

theorem valid (w : y < F.width) : y < H.width := w.trans_eq r.size.symm

theorem below (w : y < F.width) (e : In F y s) : M.B y s < X.length :=
  (r.cut.layout.below w (.inr e)).1.trans (r.cut.bound w)

theorem above (q : c < y) (w : y < F.width) (e : In F y s) : k.P ≤ M.A y s :=
  ((r.cut.late w q).trans (r.cut.layout.head w (.inl e))).le

theorem root_eq (e : In F c s) (lo : k.P ≤ M.A c s) (h : S.child c s t) : t = s :=
  le_antisymm ((S.bounds h).2.trans_eq (r.single e lo)) (S.later h)

end Root
#print axioms Root.valid
#print axioms Root.below
#print axioms Root.above
#print axioms Root.root_eq
end R5TriLayout
