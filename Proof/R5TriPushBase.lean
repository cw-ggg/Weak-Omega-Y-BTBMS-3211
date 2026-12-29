import R5TriHorizCut
import R5TriSpliceCut
import R5TriTail

/-! The unchanged columns, the cut at the next A, and the two last-column
addresses needed to spend a tail in a horizontal expansion. -/
set_option autoImplicit false
namespace R5TriPush
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriHoriz R5TriSplice IBLP IBLP.WF030
open IBLP.Shift IBLP.Shift.AtBlock R5TriMarks
variable {K c x y l d m : ℕ} {F : Frame} {X : Diagram} {M : Marks} {w : ℕ → ℕ}
  {a s t : Row} {k : Block} (p : Push F K c a l) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (b : Stage X M F c a l d k)
local notation "H" => extend F c a l
local notation "N" => build p.segments k M

theorem frozen (h : y < c) : Copy F H M N id y := by
  refine ⟨strictMono_id,rfl,?_,fun _ v => (R5TriMarks.frozen p.segments k M (v.trans_lt h)).1,
    fun _ v => (R5TriMarks.frozen p.segments k M (v.trans_lt h)).2.1,
    fun _ v => (R5TriMarks.frozen p.segments k M (v.trans_lt h)).2.2.1,
    fun _ v => (R5TriMarks.frozen p.segments k M (v.trans_lt h)).2.2.2⟩
  intro x v
  exact if_neg (p.out (v.trans_lt h))

include p in
theorem earlier (h : y < c) : (H).arrow s x y ↔ F.arrow s x y := by
  rcases lt_or_ge x c with u|u
  · exact p.frozen u
  exact iff_of_false (fun e => (u.trans' h.le).not_gt (p.shape e).1)
    (fun e => (u.trans' h.le).not_gt (p.base.shape e).1)

theorem left (A : Layout K F (out k) M) (h : y < c) (e : In H y t) : Leaf H (out k) N y t := by
  have f : Copy F H M N id y := frozen p h
  have q := A.leaf (h.trans p.source) ((f.mem le_rfl).mp e)
  exact f.leaf p.base.toOrdered q (fun z r => ⟨z,rfl,(MaxIn.congr (fun _ => earlier p h)).mp r⟩)
    (NoIn.congr (fun _ => earlier p h)).mp

include L T b in
theorem kept (pos : 1 ≤ m) : Layout K F (out k) M :=
  retain L T pos (b.pre.trans b.grow.valid.retained) (L.path.trans (b.path.trans b.grow.valid.reaches))

include L b in
theorem single (e : In F c s) (hi : k.P ≤ M.A c s) : p.segments.last c s = s := by
  apply p.source_fixed e
  rintro rfl
  exact (hi.not_gt ((L.leaf p.source e).pair.second.lt.trans
    (b.grow.edge₂.lt.trans_eq b.grow.pivot.symm))).elim

include L T b in
theorem finish (pos : 1 ≤ m) (A : Layout K H (out k) N) :
    IBLP.Path X (R5TriGeom.trim k (w m)) ∧ R (R5TriGeom.trim k (w m)) < R X ∧
      Work K H (R5TriGeom.trim k (w m)) m := by
  have z : c ≤ F.width-1 := Nat.le_sub_one_of_lt p.source
  have v : F.width-1 < F.width := Nat.sub_lt L.width (by decide)
  exact T.finish (G := H) pos b.grow.valid b.pre
    (b.grow.pivot.trans_le (L.tailHigh p.source b.adj.next))
    (R5TriMarks.boundary p.segments k M z v).2.2 (R5TriMarks.star p.segments k M z).1
    L.path b.path A

#print axioms frozen
#print axioms earlier
#print axioms left
#print axioms kept
#print axioms single
#print axioms finish
end R5TriPush
