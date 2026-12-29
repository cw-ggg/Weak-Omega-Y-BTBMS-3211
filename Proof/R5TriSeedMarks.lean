import R5TriSeedShape
import R5TriFrameChain
import R5TriStartSpec

/-! Physical slots for the initial leaves, the boundary, and the star. -/
namespace R5TriSeed
open OmegaY YNext YNext.TreeBook IBLP IBLP.Shift YNext.Band R5TriFrame R5TriStart
noncomputable section
variable {K x y i l : ℕ} {X : Diagram} {c : ℕ → ℕ → ℕ} {r : Line}

def marks (K : ℕ) (c : ℕ → ℕ → ℕ) : Marks where
  A x s := c x (2 * Function.invFun (base K) s + 1)
  B x s := if s = 0 then c x 0 else c x (2 * Function.invFun (base K) s + 2)
  starA x := c x 13
  starB x := c x 14

theorem markA : (marks K c).A x (base K i) = c x (2*i+1) := by
  simp only [marks, Function.leftInverse_invFun (base_increasing K).injective i]

theorem markB : (marks K c).B x (base K i) = c x (2*i+2) := by
  simp only [marks, if_neg (positive K i).ne',
    Function.leftInverse_invFun (base_increasing K).injective i]

theorem head : (marks K c).B x 0 = c x 0 := by simp only [marks, if_true]

theorem markPrior (hi : i ≤ 5) :
    (marks K c).prior (initial K 0) x (base K i) = c x (2*i) := by
  unfold Marks.prior
  cases i with
  | zero =>
    rcases prev_split (initial K 0) x (base K 0) with h|⟨t, lt⟩
    · rw [h, head, Nat.mul_zero]
    obtain ⟨j, _, e⟩ := leaf_iff.mp t
    exact (Nat.not_lt_zero j ((base_increasing K).lt_iff_lt.mp (e.trans_lt lt))).elim
  | succ j => rw [TreeBook.base, prev_bump (adj hi), markB, Nat.mul_succ]

theorem site (hi : i ≤ 5) : Site (initial K 0) x (base K i) := by
  rcases hi.lt_or_eq with l|rfl
  · exact .inl (leaf l)
  exact .inr rfl

/-- Slot `2*j` is the preceding B, and `2*j+1` is the corresponding A. -/
theorem cells (w : Face r (c x) (c y) l) (h : 2*i < l) :
    Cells (initial K 0) (marks K c) x y (base K i) r := by
  refine ⟨w.large, w.left.trans head.symm, ?_, ?_⟩
  · intro t ht le
    obtain ⟨j, hj, rfl⟩ := leaf_iff.mp ht
    have := (base_increasing K).le_iff_le.mp le
    rw [markPrior hj.le, markA, markPrior hj.le]
    exact w.cell _ (by omega)
  intro t ht lt
  obtain ⟨j, _, rfl⟩ := leaf_iff.mp ht
  have := (base_increasing K).lt_iff_lt.mp lt
  rw [markA, markB, markA]
  exact w.cell _ (by omega)

theorem straight (h : Seed K X c) (hx : x < 22) (hi : i < 5) :
    StraightA (initial K 0) (marks K c) x (x+1) (base K i)
      (line X ((marks K c).A (x+1) (base K i))) ∧
    StraightB (initial K 0) (marks K c) x (x+1) (base K i)
      (line X ((marks K c).B (x+1) (base K i))) := by
  have a := h.rows x hx (2*i+1) (by omega) (by omega)
  have b := h.rows x hx (2*i+2) (by omega) (by omega)
  rw [markA, markB]
  refine ⟨⟨cells a (by omega), a.pivot.trans markA.symm, a.center.trans markB.symm⟩,
    ⟨cells b (by omega), ?_, b.pivot.trans markB.symm, ?_⟩⟩
  · rw [markA, markB, markA]
    exact b.cell _ (by omega)
  intro d t
  rw [level (by omega) t, ← TreeBook.base, markA, Nat.mul_succ]
  exact b.center

theorem pair (h : Seed K X c) (hy : y < 23) (hi : i ≤ 5) :
    PairAt (initial K 0) X (marks K c) y (base K i) := by
  constructor
  · rw [markPrior hi, markA]
    exact (h.chain y hy).edge _ (by omega)
  · rw [markA, markB]
    exact (h.chain y hy).edge _ (by omega)
  rw [markA]
  cases y with
  | zero => exact .inl (h.base.quiet i (by omega))
  | succ x =>
    have a := h.rows x (by omega) (2*i+1) (by omega) (by omega)
    exact .inr ⟨x, Nat.lt_succ_self x, .inr ⟨_, site hi, a.pivot.trans markA.symm⟩⟩

end
end R5TriSeed
