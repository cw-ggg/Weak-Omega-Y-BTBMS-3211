import R5TriPasteBlock
import R5TriLayoutBase
import R5TriSpliceTable

/-! The root data used by the common reconstruction come entirely from the read block. -/
set_option autoImplicit false
namespace R5TriPaste
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook
open R5TriFrame R5TriSplice
variable {F H : Frame} {K c u m : ℕ} {b : Row} {X : Diagram} {M : Marks}
  {v : ℕ → ℕ} {k : Block}

theorem root (g : Vertical F H K c u b M k) (S : Segments F H c)
    (a : Layout K F X M) (tail : Tails F X M (m+1) v)
    (pre : X.dropLast <+: k.X.dropLast) : R5TriLayout.Root S k K X M :=
  ⟨cut g a tail pre,g.align.edit.carry.target,g.align.edit.width,
    fun _ => single g S,fun _ => middle g S,fun _ _ => edges g S⟩

theorem stage (p : Align F H K c u b b) (pos : 1 ≤ m)
    (a : Layout K F X M) (tail : Tails F X M (m+1) v) :
    ∃ (k : Block) (S : Segments F H c), IBLP.Path X k.X ∧ X.dropLast <+: k.X.dropLast ∧
      Nonempty (Vertical F H K c u b M k) ∧ Layout K F (out k) M ∧ R5TriLayout.Root S k K X M := by
  obtain ⟨k,path,pre,⟨g⟩,old⟩ := prepare a p tail pos
  obtain ⟨S⟩ := p.segments
  exact ⟨k,S,path,pre,⟨g⟩,old,root g S a tail pre⟩

end R5TriPaste
