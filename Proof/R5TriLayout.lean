import R5TriLayoutRows

/-! HZY §§6–8. Column numbers here are still those of the segmented frame. -/
namespace R5TriLayout.Root
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
open R5TriMarks (build)
variable {F H : Frame} {c x y K m : ℕ} {k : Block} {M : Marks} {X : Diagram} {s t : Row}
  {S : Segments F H c} {v : ℕ → ℕ} (r : Root S k K X M)
local notation "N" => build S k M
include r

/-- Any new A in a split segment has a straight row. For the parentless
case both addresses come directly from the image of one old pair. -/
theorem leaf (q : c ≤ y) (w : y < F.width) (e : In F y s) (h : S.child y s t)
    (lo : k.P ≤ M.A y s) : Leaf H (out k) (N) y t := by
  have C := r.column w
  have a := S.leaf e h
  refine ⟨⟨C.left (.inl a),C.right a,?_⟩,fun _ => r.straight q e h lo,?_,r.fan q w e h lo⟩
  · rcases S.post.parent_cases t y with n|⟨x,mx⟩
    · have A := C.first (.inl e)
      rw [(r.lone q e h lo n).2.1] at A
      rw [A]
      exact r.cut.calmA w (.inl e) lo (r.cut.images S w)
    obtain ⟨l,_,u,_⟩ := S.post.shape mx.edge
    exact .inr ⟨x,l,.inr ⟨t,.inl u,(r.straight q e h lo mx).1.pivot⟩⟩
  intro n
  obtain ⟨old,_,last⟩ := r.lone q e h lo n
  have B := C.last e
  rw [last] at B
  rw [B]
  exact r.cut.calmB w e old (lo.trans (r.cut.layout.leaf w e).pair.second.lt.le) (r.cut.images S w)

theorem high (e : In F c s) (lo : k.P ≤ M.A c s) : Leaf H (out k) (N) c s :=
  r.leaf le_rfl r.cut.root e (S.retained e) lo

theorem right (q : c < y) (w : y < F.width) (e : In H y t) : Leaf H (out k) (N) y t := by
  obtain ⟨s,a,h⟩ := S.cover e
  exact r.leaf q.le w a h (r.above q w a)

theorem boundary (tails : Tails F X M m v) (q : c ≤ y) (w : y < F.width) :
    Boundary K H (out k) (N) y := r.cut.boundaryOfTails S tails w q

theorem star (q : c ≤ y) (w : y+1 < F.width) : Star H (out k) (N) y := r.cut.star S w q

/-- Transport even a gap whose target head is in the borrowed middle. -/
theorem gap (q : x < y) (w : y < F.width) :
    (N).starB x < (N).B y 0 ∧ Under (out k) ((N).starB x) ((N).B y 0) := by
  rw [(r.cut.star_image S).2,r.cut.head_image S w]
  obtain ⟨l,u⟩ := r.cut.layout.gap q w
  have cap := (r.cut.layout.below w (.inl rfl)).1.trans (r.cut.bound w)
  have a := (u.trim (List.dropLast_prefix X) (by rw [List.length_dropLast]; omega)).extend
    (r.cut.pref.trans (List.dropLast_prefix _))
  have send := r.cut.send w
  exact ⟨r.cut.block.strict (Exact.can r.cut.block a send) send l,
    Exact.transport r.cut.block a (r.cut.room cap) send⟩

#print axioms leaf
#print axioms high
#print axioms right
#print axioms boundary
#print axioms star
#print axioms gap
end R5TriLayout.Root
