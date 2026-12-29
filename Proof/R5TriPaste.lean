import R5TriPasteRoot
import R5TriPasteSeam
import R5TriLayout
import R5TriTargetPhysical

/-! §8. One vertical block implements the entire Forward scan and the join. -/
set_option autoImplicit false
namespace R5TriPaste
open IBLP IBLP.WF030 IBLP.Shift OmegaY YNext.TreeBook R5TriFrame
variable {K : ℕ}

theorem strict {A H : Frame} {X : Diagram} {m c u : ℕ} {b : Row}
    (p : Align A H K c u b b) (pos : 1 ≤ m) (w : Work K A X (m+1)) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ Work K (paste A H c u b) Y m := by
  obtain ⟨M,a,v,t⟩ := w
  obtain ⟨k,S,path,pre,⟨g⟩,old,r⟩ := stage p pos a t
  have table := g.layout S old (fun _ _ _ => r.leaf) (fun _ => r.boundary t) (fun _ => r.star)
  exact ⟨_,g.finish S a t pos pre path table⟩

/-- The `Local.splice` and `Actions.splice` signatures, with Work on the original diagram. -/
theorem splice : ∀ ⦃A H X m c u⦄ ⦃b : Row⦄, IBLP.Path IBLP.D X → Align A H K c u b b →
    1 ≤ m → Work K A X (m+1) → ∃ Y, IBLP.Path X Y ∧ Work K (paste A H c u b) Y m := by
  intro A H X m c u b _ p pos w
  obtain ⟨Y,path,_,t⟩ := strict p pos w
  exact ⟨Y,path,t⟩

/-- The five-band specialization for `R5TriTarget.Cuts.paste`. -/
theorem paste : ∀ ⦃A H X m c u⦄ ⦃b : Row⦄, R5TriTarget.Zone K A → Align A H K c u b b →
    2 ≤ m → Work K A X (m+1) →
    ∃ Y, IBLP.Path X Y ∧ Work K (YNext.TreeBook.paste A H c u b) Y m := by
  intro A H X m c u b _ p pos w
  exact splice w.choose_spec.1.path p (by omega) w

end R5TriPaste
