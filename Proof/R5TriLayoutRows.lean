import R5TriLayoutBase
import R5TriMarksColumn
import R5TriCellsRows
import R5TriQuietExtra

/-! Straight rows and the no-parent rows of the high part of a block. -/
namespace R5TriLayout.Root
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.TreeBook OmegaY R5TriFrame
open R5TriMarks (build)
variable {F H : Frame} {c x y K : ℕ} {k : Block} {M : Marks} {X : Diagram} {s t : Row}
  {S : Segments F H c} (r : Root S k K X M)
local notation "N" => build S k M
include r

theorem column (w : y < F.width) : R5TriCells.Column S k M (N) y :=
  R5TriMarks.column S r.cut (R5TriMarks.rootWidth S r.cut r.single r.middle) r.edges w (r.valid w)

theorem straight (q : c ≤ y) (e : In F y s) (h : S.child y s t) (lo : k.P ≤ M.A y s)
    (m : MaxIn H t x y) :
    StraightA H (N) x y t (line (out k) ((N).A y t)) ∧
    StraightB H (N) x y t (line (out k) ((N).B y t)) := by
  obtain ⟨l,w,_,_⟩ := S.post.shape m.edge
  have wy := w.trans_eq r.size
  have u := r.below wy e
  have mx : MaxIn F s x y ∧ S.last x s = S.last y s ∧ S.child x s t := by
    rcases q.eq_or_lt with rfl|a
    · have f := r.root_eq e lo h
      subst t
      refine ⟨S.root_max.mp m,(S.frozen l (S.finish _ _)).trans (r.single e lo).symm,?_⟩
      exact (S.pull h m.edge).2
    have v := (S.max_iff a h).mp m
    exact ⟨v,S.parent_last a v,S.parent a v h⟩
  exact R5TriCells.restore r.cut.layout r.cut.block (r.column (l.trans wy)) (r.column wy)
    mx.1 lo (r.cut.room u) (fun _ pos hi => r.cut.row pos (hi.trans_lt u))
    (fun cx => (r.cut.late wy (cx.trans_lt l)).le) mx.2.1 mx.2.2

/-- A high leaf without a parent is the sole child of a parentless leaf. -/
theorem lone (q : c ≤ y) (e : In F y s) (h : S.child y s t) (lo : k.P ≤ M.A y s)
    (n : NoIn H t y) : NoIn F s y ∧ S.first y s = t ∧ S.last y s = t := by
  rcases q.eq_or_lt with rfl|a
  · have f := r.root_eq e lo h
    subst t
    exact ⟨S.root_no.mp n,S.root e,r.single e lo⟩
  have old := (S.no_iff a h).mp n
  have z := (S.single a old h).symm
  exact ⟨old,(S.singleton a old).trans z,z⟩

theorem fan (q : c ≤ y) (w : y < F.width) (e : In F y s) (h : S.child y s t)
    (lo : k.P ≤ M.A y s) (n : NoIn H t y) (a : Row) (d : ℕ) (u : Row.bump a d = t)
    (pos : 0 < d) (j : ℕ) (adj : Adj H y t j) :
    Fan (out k) ((N).prior H y t) ((N).A y t) ((N).B y t) d ((N).A y (Row.bump t j)) := by
  obtain ⟨old,first,last⟩ := r.lone q e h lo n
  obtain ⟨b,hb⟩ := (S.bump_iff r.cut.layout.frame w e (r.sound.first (r.valid w)) (d := d)).mp
    ⟨a,u.trans first.symm⟩
  obtain ⟨i,_,next⟩ := r.cut.layout.frame.follow w e
  obtain ⟨newAdj,newNext⟩ := S.next next
  rw [last] at newAdj newNext
  obtain rfl := adj.unique newAdj S.post (r.valid w)
  have p := r.cut.layout.leaf w e
  have f := p.fan old b d hb pos _ next
  have cap := (r.cut.layout.pair w next.next).first.bound
  have C := r.column w
  have A := C.first (.inl e)
  have B := C.last e
  have P := C.prior s
  rw [first] at P A
  rw [last] at B
  rw [P,A,B,←newNext,C.first next.next]
  exact R5TriHoriz.copyFanBefore f r.cut.block r.cut.pref (lo.trans p.pair.second.lt.le)
    (f.space.trans_le cap)

#print axioms column
#print axioms straight
#print axioms lone
#print axioms fan
end R5TriLayout.Root
