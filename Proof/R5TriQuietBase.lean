import R5TriFrameChain

/-! HZY §§7–8. Only the two final source edges of a relay need zero width. -/
namespace R5TriQuiet
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook R5TriFrame

variable {k : Block} {a q p v Q P t x y : ℕ} {F H : TreeBook.Frame} {M N : Marks}

theorem cell (h : AtBlock k) (scan : k.InScan t (k.row t))
    (c : Cell (k.row t) q p Q) (w : width k p = 0) :
    Cell (line (out k) (k.φ t)) (k.φ q) (k.φ p) (k.φ Q) := by
  have e := Exact.image h scan c (Nat.zero_le _)
  have z := List.length_eq_zero_iff.mp ((Exact.fill_width h scan c).trans w)
  rw [z, pathZero, show 0+1 = ([] : List ℕ).length+1 by rfl, pathEnd] at e
  exact e

theorem relay (h : AtBlock k) (lo : k.P ≤ t) (hi : t < k.X.length)
    (r : Relay (k.row t) a q p v Q P) (send : CanSend k.C a)
    (wp : width k p = 0) (wv : width k v = 0) :
    Relay (line (out k) (k.φ t)) (k.φ a) (k.φ q) (k.φ p) (k.φ v) (k.φ Q) (k.φ P) := by
  have scan := h.complex lo hi r.large
  refine ⟨?_, ?_, (Exact.forward_pivot h lo hi).trans (congrArg k.φ r.pivot),
    cell h scan r.left wp, cell h scan r.right wv⟩
  · have fd := h.actual_family lo hi (h.compatible scan).largeOut
    rw [h.foundation lo hi, (fd.parts (Nat.zero_le _)).1]
    have := fd.size
    omega
  · have minEq : (line (out k) (k.φ t)).minPt = k.φ (k.row t).minPt :=
      (h.family_growth scan (Nat.zero_le _)).2.2.1
    rw [minEq]
    rcases r.low.eq_or_lt with e|l
    · exact (congrArg k.φ e).le
    have m : CanSend k.C (k.row t).minPt :=
      h.dom lo hi.le ((k.row t).idxMem (j := 0) (by have := scan.shape.toShape.longer; omega))
    exact (h.strict send m l).le

/-- The image of a split leaf points to its first A, which can have a new name. -/
def AMap (k : Block) (F H : TreeBook.Frame) (M N : Marks) (y : ℕ) : Prop :=
  ∀ ⦃x⦄, x < y → k.φ (M.starA x) = N.starA x ∧
    ∀ ⦃s⦄, Site F x s → ∃ t, Site H x t ∧ k.φ (M.A x s) = N.A x t

theorem calm (h : AtBlock k) (lo : k.P ≤ t) (hi : t < k.X.length)
    (r : Calm F M y (k.row t)) (images : AMap k F H M N y) :
    Calm H N y (line (out k) (k.φ t)) := by
  rcases r with small|⟨x, lt, e⟩
  · exact .inl (Exact.forward_thin h lo hi small)
  refine .inr ⟨x, lt, ?_⟩
  rw [Exact.forward_pivot h lo hi]
  rcases e with e|⟨s, mem, e⟩
  · exact .inl ((congrArg k.φ e).trans (images lt).1)
  obtain ⟨u, hu, eq⟩ := (images lt).2 mem
  exact .inr ⟨u, hu, (congrArg k.φ e).trans eq⟩

theorem calm_width (h : AtBlock k) (lo : k.P ≤ t) (hi : t < k.X.length)
    (r : Calm F M y (k.row t))
    (earlier : ∀ ⦃x⦄, x < y → width k (M.starA x) = 0 ∧
      ∀ ⦃s⦄, Site F x s → width k (M.A x s) = 0) : width k t = 0 := by
  apply Exact.rate h lo hi
  rcases r with small|⟨x, lt, e⟩
  · exact .inl small
  right; right
  rcases e with e|⟨s, mem, e⟩
  · rw [e]; exact (earlier lt).1
  rw [e]; exact (earlier lt).2 mem

theorem extra_width {q p v : ℕ → ℕ} {d cap : ℕ} {X : Diagram}
    (h : AtBlock k) (lo : k.P ≤ v y) (hi : v y < k.X.length)
    (eq : k.row (v y) = line X (v y)) (r : Extra X M q p v y d cap)
    (earlier : ∀ ⦃x⦄, x < y → width k (v x) = 0) : width k (v y) = 0 := by
  apply Exact.rate h lo hi
  rw [eq]
  rcases r with fan|⟨x, lt, e⟩
  · left
    rw [Line.count, fan.pts, fan.period]
    exact le_rfl
  right; right
  rw [e.pivot]
  exact earlier lt

#print axioms AMap
#print axioms cell
#print axioms relay
#print axioms calm
#print axioms calm_width
#print axioms extra_width
end R5TriQuiet
