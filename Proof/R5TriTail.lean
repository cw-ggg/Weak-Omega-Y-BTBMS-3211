import R5TriTailTrim
import R5TriGeomDrop

/-! One tail is spent by a horizontal or vertical block. The preparatory
reads may replace the old final row and add rows above it. -/
namespace R5TriFrame.Tails
open YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
open R5TriGeom (trim trim_length drop_prefix)
variable {F G : Frame} {K i m : ℕ} {X : Diagram} {M N : Marks} {v : ℕ → ℕ} {k : Block}
variable (t : Tails F X M (m+1) v)
include t

theorem beforeLast (u : i ≤ m) : v i ≤ X.dropLast.length := by
  have l := (t.along u (Nat.le_succ _)).le.trans_lt (t.step m (Nat.lt_succ_self _)).1
  rw [List.length_dropLast,← t.last]
  omega

theorem highRange (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (lo : k.P ≤ M.B (F.width-1) F.limit) (u : i ≤ m) :
    k.P ≤ v i ∧ v i < k.X.length := by
  have l := (t.beforeLast u).trans pre.length_le
  rw [List.length_dropLast] at l
  rw [← t.base] at lo
  exact ⟨lo.trans (t.along (Nat.zero_le i) (u.trans (Nat.le_succ _))).le,
    by have := h.ne; omega⟩

/-- The old tail steps may skip arbitrary numbers of actual father edges. -/
theorem copyStep (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (lo : k.P ≤ M.B (F.width-1) F.limit) (u : i < m) :
    k.φ (v i) < k.φ (v (i+1)) ∧
    Under (trim k (v m)) (k.φ (v i)) (k.φ (v (i+1))) := by
  obtain ⟨lt,a⟩ := t.step i (Nat.lt_succ_of_lt u)
  have z := (a.trim (List.dropLast_prefix _) (t.beforeLast u)).extend
    (pre.trans (List.dropLast_prefix k.X))
  have low := (t.highRange h pre lo u.le).1
  obtain ⟨l,r⟩ := t.highRange h pre lo (i:=i+1) u
  obtain ⟨lm,rm⟩ := t.highRange h pre lo (i:=m) le_rfl
  refine ⟨Exact.blocks_ordered h low lt (Nat.zero_le _),
    (Exact.high h z r l).trim (List.take_prefix _ _) ?_⟩
  rw [trim_length h lm rm]
  rcases (t.along (show i+1 ≤ m from u) (Nat.le_succ m)).le.eq_or_lt with e|b
  · rw [e]
  exact (Exact.blocks_ordered h l b (Nat.zero_le _)).le

theorem copy (pos : 0 < m) (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (lo : k.P ≤ M.B (F.width-1) F.limit)
    (base : N.B (G.width-1) G.limit = k.φ (M.B (F.width-1) F.limit))
    (first : N.starA (G.width-1) = k.φ (M.starA (F.width-1))) :
    Tails G (trim k (v m)) N m (k.φ ∘ v) := by
  obtain ⟨l,u⟩ := t.highRange h pre lo (i:=m) le_rfl
  exact ⟨pos,(congrArg k.φ t.base).trans base.symm,(congrArg k.φ t.first).trans first.symm,
    fun _ b => t.copyStep h pre lo b,(trim_length h l u).symm⟩

theorem finish (pos : 0 < m) (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (lo : k.P ≤ M.B (F.width-1) F.limit)
    (base : N.B (G.width-1) G.limit = k.φ (M.B (F.width-1) F.limit))
    (first : N.starA (G.width-1) = k.φ (M.starA (F.width-1)))
    (p : IBLP.Path IBLP.D X) (q : IBLP.Path X k.X) (a : Layout K G (out k) N) :
    IBLP.Path X (trim k (v m)) ∧ R (trim k (v m)) < R X ∧ Work K G (trim k (v m)) m := by
  have sub : trim k (v m) <+: out k := List.take_prefix _ _
  have down := drop_prefix p q h sub
  exact ⟨down.path,down.strict,a.workOfPrefix sub (t.copy pos h pre lo base first)⟩

#print axioms beforeLast
#print axioms highRange
#print axioms copyStep
#print axioms copy
#print axioms finish
end R5TriFrame.Tails
