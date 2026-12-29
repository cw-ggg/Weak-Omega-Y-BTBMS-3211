import R5TriMarksOrder

/-! Actual path addresses, before any proof about the length of the path. -/
namespace R5TriMarks
open OmegaY YNext YNext.TreeBook R5TriFrame IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
open scoped Classical
noncomputable section
variable {F H : Frame} {c x : ℕ} {s t : Row} (S : Segments F H c) (k : Block) (M : Marks)

def source (x : ℕ) (t : Row) := if h : In H x t then (S.cover h).choose else t

def point (x : ℕ) (s : Row) :=
  pathAt (k.φ (M.A x s)) (inner (out k) (k.φ (M.A x s)) (k.φ (M.B x s))) (k.φ (M.B x s))

def build : Marks where
  A x := if x < c then M.A x else fun t =>
    if In H x t then
      let s := source S x t
      point k M x s (2 * index S x s t)
    else k.φ (M.A x t)
  B x := if x < c then M.B x else fun t =>
    if In H x t then
      let s := source S x t
      if t = S.last x s then k.φ (M.B x s) else point k M x s (2 * index S x s t + 1)
    else k.φ (M.B x t)
  starA x := if x < c then M.starA x else k.φ (M.starA x)
  starB x := if x < c then M.starB x else k.φ (M.starB x)

local notation "N" => build S k M

theorem frozen (h : x < c) : (N).A x = M.A x ∧ (N).B x = M.B x ∧
    (N).starA x = M.starA x ∧ (N).starB x = M.starB x := by
  simp only [build,if_pos h,and_self]

theorem source_eq (e : In F x s) (h : S.child x s t) : source S x t = s := by
  have a := S.leaf e h
  rw [source,dif_pos a]
  exact disjoint S (S.cover a).choose_spec.2 h

theorem atA (z : c ≤ x) (e : In F x s) (h : S.child x s t) :
    (N).A x t = point k M x s (2 * index S x s t) := by
  simp only [build,if_neg z.not_gt,if_pos (S.leaf e h),source_eq S e h]

theorem atB (z : c ≤ x) (e : In F x s) (h : S.child x s t) (ne : t ≠ S.last x s) :
    (N).B x t = point k M x s (2 * index S x s t + 1) := by
  simp only [build,if_neg z.not_gt,if_pos (S.leaf e h),source_eq S e h,if_neg ne]

theorem first (z : c ≤ x) (e : In F x s) :
    (N).A x (S.first x s) = k.φ (M.A x s) := by
  rw [atA S k M z e (S.start _ _),index_first,Nat.mul_zero,point,pathZero]

theorem last (z : c ≤ x) (e : In F x s) :
    (N).B x (S.last x s) = k.φ (M.B x s) := by
  have h := S.finish x s
  simp only [build,if_neg z.not_gt,if_pos (S.leaf e h),source_eq S e h,if_true]

theorem head (z : c ≤ x) (w : x < F.width) : (N).B x 0 = k.φ (M.B x 0) := by
  have a : ¬ In H x 0 := by
    intro v
    obtain ⟨s,e,h⟩ := S.cover v
    exact (lt_irrefl _) (positive S w e h)
  simp only [build,if_neg z.not_gt,if_neg a]

theorem prior (z : c ≤ x) (w : x < F.width) (s : Row) :
    (N).prior H x (S.first x s) = k.φ (M.prior F x s) := by
  unfold Marks.prior
  rcases prev_first S w s with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b,head S k M z w]
  rw [b,last S k M z a]

theorem boundary (z : c ≤ x) (w : x < F.width) :
    (N).prior H x H.limit = k.φ (M.prior F x F.limit) ∧
    (N).A x H.limit = k.φ (M.A x F.limit) ∧ (N).B x H.limit = k.φ (M.B x F.limit) := by
  have a : ¬ In H x F.limit := by
    intro v
    obtain ⟨s,e,h⟩ := S.cover v
    exact (S.strict h (S.start x F.limit) (S.orig.bounded w e)).ne (S.top x).symm
  have q := prior S k M z w F.limit
  rw [S.top] at q
  rw [S.limit]
  refine ⟨q,?_⟩
  simp only [build,if_neg z.not_gt,if_neg a,and_self]

theorem star (z : c ≤ x) : (N).starA x = k.φ (M.starA x) ∧ (N).starB x = k.φ (M.starB x) := by
  simp only [build,if_neg z.not_gt,and_self]

theorem site (z : c ≤ x) (w : x < F.width) (e : Site F x s) :
    (N).A x (S.first x s) = k.φ (M.A x s) := by
  rcases e with e|rfl
  · exact first S k M z e
  rw [S.top,←S.limit]
  exact (boundary S k M z w).2.1.trans (by rw [S.limit])

theorem atPrior (z : c ≤ x) (w : x < F.width) (e : In F x s) (h : S.child x s t)
    (ne : t ≠ S.first x s) :
    (N).prior H x t = point k M x s (2 * index S x s t - 1) := by
  obtain ⟨m,l,j⟩ := prev_inside S w e h ne
  unfold Marks.prior
  rw [atB S k M z e m (l.trans_le (S.bounds h).2).ne,j]
  congr 1

end
end R5TriMarks
