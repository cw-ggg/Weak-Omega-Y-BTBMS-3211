import R5ZFeeEarlyBodies
/-! 空副列的低片可从原区间直接读出。仅在右侧对应一个非空真后体时比较两份内容。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {q d i u v m f : ℕ} {g h : Addr}
  {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {D : Fill γ β ν}
  {S T : List Word} {X Y : List (Bundle γ β ν)}

structure Hollow (S : List Word) (X : List (Bundle γ β ν)) : Prop where
  len : S.length = X.length
  nil : ∀ i (a : i < S.length), S[i] = [] → X[i]'(len ▸ a) = blank γ β ν

theorem boundary_nil (l : i < S.length) (n : S[i] = []) (u : ℕ) :
    ∃ v, (ranges u S)[i]'(by rw [ranges_size];exact l) = (v,v+1) := by
  induction S generalizing i u with
  | nil => simp at l
  | cons W S ih =>
    cases i with
    | zero =>
      rw [List.getElem_cons_zero] at n;subst W
      exact ⟨u,rfl⟩
    | succ i =>
      have y : i < S.length := by simpa using l
      exact ih y n (u+1+W.length)

theorem hollow_issued (A : Table) (D : Fill γ β ν) (f m : ℕ) (h : Addr) :
    Hollow (mirrors A f m h) (openedBodies A (priceStop A) D f m h) := by
  refine ⟨by rw [openedBodies,List.length_map,read_count],?_⟩
  intro i l n
  obtain ⟨v,t⟩ := boundary_nil l n (f+1)
  simp only [openedBodies,readBundles,rawRanges,List.getElem_map,t,read_blank];rfl

theorem Hollow.move (p : Hollow S X) (q d : ℕ) : Hollow (S.map (moveWord q d)) X := by
  refine ⟨by rw [List.length_map,p.len],?_⟩
  intro i l n
  rw [List.getElem_map] at n;unfold moveWord at n;rw [List.map_eq_nil_iff] at n
  exact p.nil _ (by simpa using l) n

variable [LinearOrder γ] [LinearOrder β]

def PieceCheck (S T : List Word) (X Y : List (Bundle γ β ν)) :=
  ∀ i (s : i < S.length) (t : i < T.length) (x : i < X.length) (y : i < Y.length),
    S.take i = T.take i → X.take i = Y.take i → T[i] ≠ [] → S[i] ≤ T[i] →
    X[i] < Y[i] ∨ X[i] = Y[i] ∧ S[i] = T[i]

theorem PieceCheck.matched (p : PieceCheck S T X Y) (l : Hollow S X) (r : Hollow T Y) :
    Matched S T (X.map asCell) (Y.map asCell) := by
  refine ⟨by rw [List.length_map,l.len],by rw [List.length_map,r.len],?_⟩
  intro i a b e c
  have x := l.len ▸ a
  have y := r.len ▸ b
  rw [← List.map_take,← List.map_take] at c
  have j := (list_strict asCell_strict).injective c
  rw [List.getElem_map,List.getElem_map]
  constructor
  · intro z
    apply asCell_strict.monotone
    by_cases h : T[i] = []
    · rw [l.nil i a (z.trans h),r.nil i b h]
    exact (p i a b x y e j h z.le).elim le_of_lt (fun u => u.1.le)
  intro z
  have h : T[i] ≠ [] := fun h => (List.not_lt_nil _ (z.trans_eq h))
  exact asCell_strict ((p i a b x y e j h z.le).resolve_right (fun b => z.ne b.2))
end
end R5Z.Fee.Pieces
