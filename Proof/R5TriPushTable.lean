import R5TriPushBase
import R5TriHorizResolve
import R5TriQuietExtra

/-! Assemble and trim a physical table. Only the new leaf rows on and after
the root column require the specialized low and high growth calculations. -/
set_option autoImplicit false
namespace R5TriPush
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriHoriz IBLP IBLP.WF030
open IBLP.Shift IBLP.Shift.AtBlock R5TriMarks
variable {K c x y l d m : ℕ} {F : Frame} {X : Diagram} {M : Marks} {w : ℕ → ℕ}
  {a s t : Row} {k : Block} (p : Push F K c a l) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (b : Stage X M F c a l d k)
local notation "H" => extend F c a l
local notation "N" => build p.segments k M
include L T b

theorem gap (q : x < y) (v : y < F.width) :
    (N).starB x < (N).B y 0 ∧ Under (out k) ((N).starB x) ((N).B y 0) := by
  have f := b.cut L T p
  rw [(f.star_image p.segments).2,f.head_image p.segments v]
  have u := (L.below v (.inl rfl)).1.trans (f.bound v)
  have h := ((L.gap q v).2.trim (List.dropLast_prefix X) (by rw [List.length_dropLast]; omega)).extend
    (b.pre.trans (List.dropLast_prefix k.X))
  have z := f.send v
  exact ⟨f.block.toSetUp.strict (Exact.can f.block h z) z (L.gap q v).1,
    Exact.transport f.block h (f.room u) z⟩

theorem layout (pos : 1 ≤ m)
    (lo : ∀ ⦃s t⦄, In F c s → s ≤ a → p.segments.child c s t → Leaf H (out k) N c t)
    (hi : ∀ ⦃y s t⦄, c ≤ y → y < F.width → In F y s → p.segments.child y s t →
      k.P ≤ M.A y s → Leaf H (out k) N y t) : Layout K H (out k) N := by
  have A := kept L T b pos
  have f := b.cut L T p
  refine ⟨A.path,p.sound,A.width,?_,?_,?_,fun _ _ q v => gap p L T b q v⟩
  · intro y t v n
    rcases lt_or_ge y c with q|q
    · exact left p A q n
    obtain ⟨s,e,h⟩ := p.segments.cover n
    rcases q.eq_or_lt with rfl|q
    · rcases le_or_gt s a with j|j
      · exact lo e j h
      exact hi le_rfl v e h (b.high L p e j)
    exact hi q.le v e h ((f.late v q).trans (L.head v (.inl e))).le
  · intro y v
    rcases lt_or_ge y c with q|q
    · exact (frozen (k := k) (M := M) p q).boundary (A.boundary v)
    exact f.boundaryOfTails p.segments T v q
  intro y v
  rcases lt_or_ge y c with q|q
  · exact (frozen (k := k) (M := M) p q).star (A.star v)
  exact f.star p.segments v q

#print axioms gap
#print axioms layout
end R5TriPush
