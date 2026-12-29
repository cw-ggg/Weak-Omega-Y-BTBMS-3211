import R5TriPasteBlock
import R5TriSpliceTable

/-! The physical seam of the joined table, including the case b = 1. -/
set_option autoImplicit false
namespace R5TriPaste
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook
open R5TriFrame R5TriSplice
variable {F H : Frame} {K c u : ℕ} {b : Row} {M : Marks} {k : Block}
  (g : Vertical F H K c u b M k) (S : Segments F H c)
local notation "G" => paste F H c u b
local notation "J" => R5TriSplice.join M (R5TriMarks.build S k M) c u
include g

theorem seam : (J).B u 0 = M.B u 0 ∧ (J).prior G u b = M.prior F u b ∧
    (J).A u b = k.φ k.P ∧ k.X.length ≤ (J).A u b ∧
    Qedge (out k) (M.prior F u b) ((J).A u b) := by
  have fixed := g.fixed S
  have copyA := (g.copy S c).A c le_rfl
  rw [OmegaY.PTO.old_cut g.align.cu] at copyA
  have i := (g.align.orig.shape g.align.edge).2.2.1
  have atCut := R5TriMarks.first S k M le_rfl i
  rw [S.root i,←g.pivot] at atCut
  refine ⟨fixed.head,fixed.prior g.align le_rfl,?_,?_,?_⟩
  · rw [copyA,atCut]
  · rw [copyA,atCut]; exact g.stage.above le_rfl
  rw [copyA]
  exact (R5TriGeom.root_splice g.align S g.stage g.first g.control).2.2

theorem lower (old : Layout K F (out k) M) :
    ∀ ⦃s⦄, In F u s → s < b →
      (J).A u s = M.A u s ∧ (J).B u s = M.B u s ∧ Leaf G (out k) J u s := by
  intro s i l
  have f := g.fixed S
  exact ⟨f.lowA s i l,f.lowB s i l,f.low_leaf g.align l i (old.leaf g.align.uw i)⟩

end R5TriPaste
