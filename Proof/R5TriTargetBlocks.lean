import R5TriTargetPhysical
import R5TriTail

/-! To discharge either cut, it is enough to exhibit the untrimmed final native block. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext.TreeBook R5TriFrame
open OmegaY (Row)
variable {K m : ℕ} {A B : Frame} {X : Diagram} {M : Marks} {v : ℕ → ℕ}

/-- The physical input prefix persists up to the last row. Only the two terminal
marks are required explicitly in addition to the new layout. -/
def BlockResult (K : ℕ) (A B : Frame) (X : Diagram) (M : Marks) :=
  ∃ (k : Block) (N : Marks), IBLP.Path X k.X ∧ X.dropLast <+: k.X.dropLast ∧ AtBlock k ∧
    k.P ≤ M.B (A.width-1) A.limit ∧ Layout K B (out k) N ∧
    N.B (B.width-1) B.limit = k.φ (M.B (A.width-1) A.limit) ∧
    N.starA (B.width-1) = k.φ (M.starA (A.width-1))

theorem BlockResult.finish (r : BlockResult K A B X M) (a : Layout K A X M)
    (t : Tails A X M (m+1) v) (p : 0 < m) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ Work K B Y m := by
  obtain ⟨k,N,q,s,h,l,w,b,e⟩ := r
  exact ⟨_,t.finish p h s l b e a.path q w⟩

structure Blocks (K : ℕ) : Prop where
  push : ∀ ⦃A X M v m c a l⦄, Zone K A → Push A K c a l → 2 ≤ m →
    Layout K A X M → Tails A X M (m+1) v → BlockResult K A (extend A c a l) X M
  paste : ∀ ⦃A H X M v m c u⦄ ⦃b : Row⦄, Zone K A → Align A H K c u b b → 2 ≤ m →
    Layout K A X M → Tails A X M (m+1) v → BlockResult K A (YNext.TreeBook.paste A H c u b) X M

theorem Blocks.cuts (g : Blocks K) : Cuts K := by
  constructor
  · rintro A X m c a l z p h ⟨M,w,v,t⟩
    obtain ⟨Y,q,_,u⟩ := (g.push z p h w t).finish w t (by omega)
    exact ⟨Y,q,u⟩
  rintro A H X m c u b z p h ⟨M,w,v,t⟩
  obtain ⟨Y,q,_,u⟩ := (g.paste z p h w t).finish w t (by omega)
  exact ⟨Y,q,u⟩

end R5TriTarget
