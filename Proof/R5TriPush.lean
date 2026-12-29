import R5TriPushRoot
import R5TriHorizLeaf
import R5TriLayout
import R5TriTargetPhysical

/-! A horizontal insertion spends exactly one tail. The rank decrease already
holds at this step, although only a path is used by the finite schedule. -/
set_option autoImplicit false
namespace R5TriPush
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriHoriz IBLP IBLP.WF030
open IBLP.Shift IBLP.Shift.AtBlock R5TriMarks
variable {K c l d m : ℕ} {F : Frame} {X : Diagram} {M : Marks} {w : ℕ → ℕ}
  {a : Row} {k : Block}

theorem table (p : Push F K c a l) (L : Layout K F X M) (T : Tails F X M (m+1) w)
    (b : Stage X M F c a l d k) (pos : 1 ≤ m) :
    Layout K (extend F c a l) (out k) (build p.segments k M) := by
  have r := root p L T b pos
  exact layout p L T b pos (fun _ _ e u h => b.lowLeaf L T p e u h)
    (fun _ _ _ q v e h u => r.leaf q v e h u)

theorem strict (p : Push F K c a l) (pos : 1 ≤ m) (hx : Work K F X (m+1)) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ Work K (extend F c a l) Y m := by
  obtain ⟨M,L,w,T⟩ := hx
  obtain ⟨d,k,b⟩ := R5TriHoriz.realize L T p
  exact ⟨_,finish p L T b pos (table p L T b pos)⟩

theorem localPush : ∀ ⦃F X m c a l⦄, IBLP.Path IBLP.D X → Push F K c a l →
    1 ≤ m → Work K F X (m+1) → ∃ Y, IBLP.Path X Y ∧ Work K (extend F c a l) Y m := by
  intro F X m c a l _ p pos hx
  obtain ⟨Y,q,_,hy⟩ := strict p pos hx
  exact ⟨Y,q,hy⟩

theorem push : ∀ ⦃F X m c a l⦄, R5TriTarget.Zone K F → Push F K c a l →
    2 ≤ m → Work K F X (m+1) → ∃ Y, IBLP.Path X Y ∧ Work K (extend F c a l) Y m := by
  intro F X m c a l _ p pos hx
  obtain ⟨Y,q,_,hy⟩ := strict p (by omega) hx
  exact ⟨Y,q,hy⟩

#print axioms table
#print axioms strict
#print axioms localPush
#print axioms push
end R5TriPush
