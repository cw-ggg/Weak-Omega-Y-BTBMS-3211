import R5TriMarksBase

/-! A length certificate on the actual parent chain suffices for both edges at every child. -/
namespace R5TriMarks
open OmegaY YNext YNext.TreeBook R5TriFrame IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
noncomputable section
variable {F H : Frame} {c x : ℕ} {s t : Row} {S : Segments F H c} {k : Block} {M : Marks}

structure Span (S : Segments F H c) (k : Block) (M : Marks) (x : ℕ) (s : Row) : Prop where
  left : Qedge (out k) (k.φ (M.prior F x s)) (k.φ (M.A x s))
  road : Road (out k) (k.φ (M.A x s))
    (inner (out k) (k.φ (M.A x s)) (k.φ (M.B x s))) (k.φ (M.B x s))
  len : (inner (out k) (k.φ (M.A x s)) (k.φ (M.B x s))).length = growth S x s

local notation "N" => build S k M

theorem Span.of_inserted (a : Qedge (out k) (k.φ (M.prior F x s)) (k.φ (M.A x s)))
    (b : Inserted (out k) (k.φ (M.A x s)) (growth S x s) (k.φ (M.B x s))) : Span S k M x s :=
  ⟨a,by rw [b.inner_eq]; exact b.road,b.length⟩

theorem thin {a v : ℕ} (p : AtBlock k) (lo : k.P ≤ v) (hi : v < k.X.length)
    (e : Qedge k.X a v) (q : width k v = 0) : Qedge (out k) (k.φ a) (k.φ v) := by
  have h := (Exact.inserted_edge p lo hi e).last
  rwa [q,Nat.add_zero] at h

theorem Span.high (p : AtBlock k) (lo : k.P ≤ M.A x s) (hi : M.B x s < k.X.length)
    (a : Qedge k.X (M.prior F x s) (M.A x s)) (b : Qedge k.X (M.A x s) (M.B x s))
    (wa : width k (M.A x s) = 0) (wb : width k (M.B x s) = growth S x s) : Span S k M x s := by
  apply Span.of_inserted (thin p lo (b.lt.trans hi) a wa)
  rw [←wb]
  exact Exact.inserted_edge p (lo.trans b.lt.le) hi b

namespace Span
variable (q : Span S k M x s)
include q

theorem right_at (z : c ≤ x) (e : In F x s) (h : S.child x s t) :
    (N).B x t = point k M x s (2 * index S x s t + 1) := by
  by_cases ht : t = S.last x s
  · subst t
    rw [last S k M z e,← show growth S x s = 2 * index S x s (S.last x s) from rfl,
      ←q.len,point,pathEnd]
  exact atB S k M z e h ht

theorem edges (z : c ≤ x) (w : x < F.width) (e : In F x s) (h : S.child x s t) :
    Qedge (out k) ((N).prior H x t) ((N).A x t) ∧ Qedge (out k) ((N).A x t) ((N).B x t) := by
  have ub := (index_le S e h).trans_eq q.len.symm
  constructor
  · by_cases ht : t = S.first x s
    · subst t
      rw [prior S k M z w,first S k M z e]
      exact q.left
    obtain ⟨_,_,j⟩ := prev_inside S w e h ht
    rw [atPrior S k M z w e h ht,atA S k M z e h]
    have g := q.road.each (i:=2 * index S x s t - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * index S x s t)] at g
    exact g
  rw [atA S k M z e h,q.right_at z e h]
  exact q.road.each ub

end Span

theorem consecutive {a b n i : ℕ} {X : Diagram} (q : Inserted X a n b) (l : i ≤ n) :
    pathAt a (inner X a b) b i = a + i := by
  cases i with
  | zero => exact pathZero
  | succ i =>
    have r : i < (List.range' (a+1) n).length := by rw [List.length_range']; omega
    rw [q.inner_eq,pathAt,List.getElem?_cons_succ,List.getElem?_eq_getElem r,
      Option.getD_some,List.getElem_range']
    omega

/-- Only the incoming B edge has to be high for the address arithmetic. -/
theorem addresses (p : AtBlock k) (lo : k.P ≤ M.B x s) (hi : M.B x s < k.X.length)
    (b : Qedge k.X (M.A x s) (M.B x s)) (wb : width k (M.B x s) = growth S x s)
    (z : c ≤ x) (w : x < F.width) (e : In F x s) (h : S.child x s t) :
    (N).A x t = k.φ (M.A x s) + 2 * index S x s t ∧
    (t ≠ S.last x s → (N).B x t = k.φ (M.A x s) + (2 * index S x s t + 1)) ∧
    (t ≠ S.first x s → (N).prior H x t = k.φ (M.A x s) + (2 * index S x s t - 1)) := by
  have r := Exact.inserted_edge p lo hi b
  rw [wb] at r
  refine ⟨(atA S k M z e h).trans (consecutive r (index_le S e h)),fun ne => ?_,fun ne => ?_⟩
  · exact (atB S k M z e h ne).trans (consecutive r (index_lt S e h ne).le)
  exact (atPrior S k M z w e h ne).trans
    (consecutive r ((Nat.sub_le _ _).trans (index_le S e h)))

end
end R5TriMarks
