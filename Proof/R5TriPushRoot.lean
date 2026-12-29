import R5TriPushTable
import R5TriLayoutBase
import R5TriHorizAddress

/-! Before the high region the first copy has its old pair of edges. For
the new copy these are precisely the second and third edges of Growth. -/
set_option autoImplicit false
namespace R5TriPush
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriHoriz IBLP IBLP.WF030
open IBLP.Shift IBLP.Shift.AtBlock R5TriMarks
variable {K c l d m : ℕ} {F : Frame} {X : Diagram} {M : Marks} {w : ℕ → ℕ}
  {a s t : Row} {k : Block} (p : Push F K c a l) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (b : Stage X M F c a l d k)
local notation "H" => extend F c a l
local notation "N" => build p.segments k M
include L T b

theorem root (pos : 1 ≤ m) : R5TriLayout.Root p.segments k K X M := by
  refine ⟨b.cut L T p,p.sound,rfl,fun _ e h => single p L b e h,
    fun _ e _ => b.widthB L T p e,?_⟩
  intro s t e q h
  have le : s ≤ a := le_of_not_gt fun j => q.not_ge (b.high L p e j)
  by_cases eq : t = s
  · subst t
    rw [b.addrPrior L p e le,b.addrA L p e le,b.addrB L p e le]
    have old := ((kept L T b pos).leaf p.source e).pair
    exact ⟨old.first,old.second⟩
  have y : s = a := by
    by_contra v
    exact eq (le_antisymm ((p.segments.bounds h).2.trans_eq (Stage.last_other p e v))
      (p.segments.later h))
  subst s
  have z : t = a.bump l := by
    change Push.child F c a l c a t at h
    exact (h.resolve_right (fun j => eq j.2.2)).trans (Stage.last_a p)
  rw [z,b.secondPrior p,b.secondA p,Stage.secondB p]
  exact ⟨b.grow.edge₂,b.grow.edge₃⟩

#print axioms root
end R5TriPush
