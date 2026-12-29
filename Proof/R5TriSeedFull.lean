import R5TriSeedMarks

/-! Read the initial frame from the physical rows of the truncated 23-column diagram. -/
namespace R5TriSeed
open OmegaY YNext YNext.TreeBook IBLP IBLP.Shift YNext.Band R5TriFrame R5TriStart
variable {K x y i : ℕ} {X : Diagram} {c : ℕ → ℕ → ℕ} {s : Row}

theorem baseFan (h : Seed K X c) (hi : i < 5) :
    Fan X (c 0 (2*i+2)) (c 0 (2*i+3)) (c 0 (2*i+4)) K (c 0 (2*i+5)) := by
  have b := h.base.blue i (by omega)
  refine ⟨by rw [b], by rw [b], h.base.room i hi, ?_⟩
  intro t l u
  rw [h.base.twigs i hi t l u]
  exact ⟨rfl, rfl⟩

theorem leafRows (h : Seed K X c) (hy : y < 23) (t : In (initial K 0) y s) :
    Leaf (initial K 0) X (marks K c) y s := by
  obtain ⟨i, hi, rfl⟩ := leaf_iff.mp t
  refine ⟨pair h hy hi.le, ?_, ?_, ?_⟩
  · intro x p
    obtain ⟨rfl, _, _⟩ := parent_iff.mp p
    exact straight h (by omega) hi
  · intro n
    obtain rfl := (noIn_iff hy t).mp n
    left
    rw [markB]
    cases i with
    | zero => exact h.base.bottom
    | succ j =>
      rw [Nat.mul_succ, show 2*j+2+2 = 2*j+4 by omega, h.base.blue j (by omega)]
      exact le_rfl
  intro n a d e p j u
  obtain rfl := (noIn_iff hy t).mp n
  rw [markPrior hi.le, markA, markB, level hy u, ← TreeBook.base, markA]
  cases i with
  | zero =>
    have z := congrArg (fun b : Row => b.coeff d) e
    change (Row.bump a d).coeff d = (Row.ofList [1]).coeff d at z
    rw [Row.coeff_bump_at, Row.coeff_ofList_above _ _ p] at z
    omega
  | succ i =>
    rw [TreeBook.base] at e
    rw [PTO.bump_degree e, Nat.mul_succ, Nat.mul_succ]
    exact baseFan h (by omega : i < 5)

/-- Both extra pairs use the final two cells of a face. Its minimum is the column head. -/
theorem relay (h : Seed K X c) (hx : x < 22) (hi : i ≤ 12) :
    Relay (line X (c (x+1) (i+2))) ((marks K c).B x 0)
      (c x i) (c x (i+1)) (c x (i+2)) (c (x+1) i) (c (x+1) (i+1)) := by
  have b := h.rows x hx (i+2) (by omega) (by omega)
  exact ⟨b.large, (head.trans b.left.symm).le, b.pivot, b.cell i (by omega),
    b.cell (i+1) (by omega)⟩

theorem boundary (h : Seed K X c) (hy : y < 23) :
    Boundary K (initial K 0) X (marks K c) y := by
  refine ⟨pair h hy (i := 5) le_rfl, ?_⟩
  unfold Extra
  simp only [endpoint, markPrior (i := 5) le_rfl, markA, markB]
  cases y with
  | zero => exact .inl (baseFan h (i := 4) (by decide))
  | succ x => exact .inr ⟨x, Nat.lt_succ_self x, relay h (by omega) (i := 10) (by decide)⟩

theorem star (h : Seed K X c) (hy : y < 23) :
    Star (initial K 0) X (marks K c) y := by
  refine ⟨?_, (h.chain y hy).edge 13 (by decide), ?_, ?_⟩
  · rw [endpoint, markB]
    exact (h.chain y hy).edge 12 (by decide)
  · cases y with
    | zero => exact .inl (h.base.quiet 6 (by decide))
    | succ x => exact .inr ⟨x, Nat.lt_succ_self x,
        .inl (h.rows x (by omega) 13 (by decide) (by decide)).pivot⟩
  unfold Extra
  simp only [endpoint, markB]
  cases y with
  | zero =>
    left
    change Fan X (c 0 12) (c 0 13) (c 0 14) 1 (c 0 14 + 1)
    have b : line X (c 0 14) = IBLP.WF030.three (c 0 12) (c 0 13) (c 0 14) :=
      h.base.blue 5 (by decide)
    exact ⟨by rw [b], by rw [b], by omega, fun _ _ _ => by omega⟩
  | succ x => exact .inr ⟨x, Nat.lt_succ_self x, relay h (by omega) (i := 12) le_rfl⟩

theorem gap (h : Seed K X c) (l : x < y) (hy : y < 23) :
    c x 14 < c y 0 ∧ Under X (c x 14) (c y 0) := by
  induction y with
  | zero => omega
  | succ z ih =>
    obtain ⟨u, b⟩ := h.link z (by omega)
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · exact ⟨b, u⟩
    obtain ⟨p, q⟩ := ih lt (by omega)
    have e := (h.chain z (by omega)).between (Nat.zero_le 14) le_rfl
    exact ⟨(p.trans_le e.le).trans b, (q.trans e).trans u⟩

theorem layout (h : Seed K X c) : Layout K (initial K 0) X (marks K c) := by
  refine ⟨h.valid, begin_sound K 3 23, by rw [width]; decide,
    fun _ _ hy t => leafRows h hy t, fun _ hy => boundary h hy,
    fun _ hy => star h (Nat.lt_of_succ_lt hy), ?_⟩
  intro x y l hy
  rw [head]
  exact gap h l hy

theorem full (h : Seed K X c) : Full K (initial K 0) X :=
  ⟨marks K c, layout h, star h (y := 22) (by decide), h.last⟩

end R5TriSeed
