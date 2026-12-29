import R5TriAbsorbParent
import YNext.TreeSentinel

/-! The five real leaves and the upper endpoint in the zero-arity frame. -/
namespace R5TriSeed
open OmegaY YNext.TreeBook

variable {K x y i d : ℕ} {s : Row}

theorem width (K : ℕ) : (initial K 0).width = 23 := rfl

theorem endpoint (K : ℕ) : (initial K 0).limit = base K 5 := rfl

theorem leaf_iff : In (initial K 0) x s ↔ ∃ i, i < 5 ∧ base K i = s := by
  change s ∈ (Finset.range 5).image (base K) ↔ _
  simp only [Finset.mem_image, Finset.mem_range]

theorem leaf (h : i < 5) : In (initial K 0) x (base K i) :=
  leaf_iff.mpr ⟨_, h, rfl⟩

theorem positive (K i : ℕ) : (0 : Row) < base K i :=
  Row.zero_lt_one.trans_le ((base_increasing K).monotone (Nat.zero_le i))

theorem adj (h : i < 5) : Adj (initial K 0) x (base K i) K := by
  refine ⟨⟨leaf h, ?_⟩, ?_⟩
  · intro t ht lt
    obtain ⟨j, _, rfl⟩ := leaf_iff.mp ht
    exact (base_increasing K).monotone (Nat.succ_le_of_lt ((base_increasing K).lt_iff_lt.mp lt))
  · rcases (Nat.succ_le_of_lt h).lt_or_eq with l|e
    · exact .inl (leaf l)
    exact .inr (congrArg (base K) e)

theorem level (hx : x < 23) (a : Adj (initial K 0) x s d) : d = K := by
  obtain ⟨i, hi, rfl⟩ := leaf_iff.mp a.leaf
  exact a.unique (adj hi) (begin_sound K 3 23).toOrdered hx

theorem parent_iff : MaxIn (initial K 0) s x y ↔
    y = x + 1 ∧ y < 23 ∧ In (initial K 0) y s := by
  constructor
  · intro h
    obtain ⟨lt, b, t⟩ := h.edge
    have le := h.greatest (z := y-1) ⟨by omega, b, t⟩
    exact ⟨by omega, b, t⟩
  rintro ⟨rfl, b, t⟩
  exact ⟨⟨Nat.lt_succ_self x, b, t⟩, fun _ e => Nat.le_of_lt_succ e.1⟩

theorem noIn_iff (hy : y < 23) (ht : In (initial K 0) y s) :
    NoIn (initial K 0) s y ↔ y = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_not_pos fun l => h 0 ⟨l, hy, ht⟩
  rintro rfl x e
  exact Nat.not_lt_zero _ e.1

end R5TriSeed
