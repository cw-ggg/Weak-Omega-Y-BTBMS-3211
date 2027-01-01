import R5ZFeeRankedStrict
/-! `price` 取含付款父的初段，恰为该父的完整次行链再加本父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q r i d j x m : ℕ} {H h : Addr}

def priceCut (A : Table) (x m : ℕ) := (pathOf A x).take ((pathOf A x).idxOf m + 1)

theorem to_payer (e : m ∈ pathOf A x) :
    (pathOf A x).take ((pathOf A x).idxOf m) = pathOf A m := by
  rw [← path_before e]
  have s := path_sorted A x
  generalize pathOf A x = L at s e ⊢
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨k,t⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp e with rfl|e
    · have u : L.filter (fun i => decide (i < m)) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ w => by simpa using (k _ w).not_gt)
      simp [u]
    have l := k m e
    simp [l.ne,l,ih t e]

theorem price_cut (e : m ∈ pathOf A x) : priceCut A x m = pathOf A m ++ [m] := by
  have t := List.idxOf_lt_length_iff.mpr e
  rw [priceCut,List.take_succ_eq_append_getElem t,List.getElem_idxOf t,to_payer e]

theorem price_owner (p : Pieces.Issuer A x m h) (s : Anchors A) (o : A.Ordered) (u : A publicRow 2 x) :
    priceCut A x m = pathOf A x := by
  rw [price_cut (s.supplied o u p.last.paid.1 (s.positive o p.last.paid.1 p.positive).1).2]
  exact (s.chain o u (p.second s o u)).2.symm

theorem unrank_end (A : Table) (m : ℕ) : unrank A m (positionOf A m) = m := by
  simp [positionOf,unrank]

theorem unrank_mem (b : i ≤ positionOf A m) : unrank A m i ∈ pathOf A m ++ [m] := by
  rcases b.eq_or_lt with rfl|l
  · rw [unrank_end];simp
  exact List.mem_append.mpr (.inl (by rw [unrank,dif_pos (show i < (pathOf A m).length from l)];exact List.getElem_mem l))

theorem unrank_cut (u : m ∈ pathOf A x) (b : i ≤ positionOf A m) : (priceCut A x m).idxOf (unrank A m i) = i := by
  have y : (priceCut A x m).Nodup := (List.Pairwise.take (i:=(pathOf A x).idxOf m + 1) (path_sorted A x)).nodup
  rw [price_cut u] at y ⊢
  have hi : i < (pathOf A m ++ [m]).length := by simp only [List.length_append,List.length_singleton];exact Nat.lt_succ_of_le b
  have w : unrank A m i = (pathOf A m ++ [m])[i] := by
    rcases b.eq_or_lt with rfl|l
    · rw [unrank_end,List.getElem_append_right (show (pathOf A m).length ≤ positionOf A m from le_rfl)];simp [positionOf]
    change i < (pathOf A m).length at l
    rw [unrank,dif_pos l,List.getElem_append_left l]
  rw [w];exact y.idxOf_getElem i hi
end
end R5Z.Fee
