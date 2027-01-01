import R5ZFeeGateRange
/-! 在共同前缀的末端改小一格。除了最后的空副列，连续副列的真实区间逐一保持。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d x i u v m f y z : ℕ} {g h : Addr} {L : List (ℕ × ℕ)} {s : Symbol}

theorem after_smaller (l : A.Same B x) (a : x < A.n) (b : x < B.n)
    (p : records B x < records A x) (k : f < x) : after B f < after A f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [List.lt_iff_exists]
  refine .inr ⟨j,by rw [after_len];omega,by rw [after_len];omega,?_,?_⟩
  · intro i t
    rw [real,real];exact (Pieces.records_before l (by omega)).symm
  rw [real,real];exact p

theorem RootRange.prefix (t : RootRange A s u v) (w : A.Same B x) (o : B.Ordered)
    (b : x < B.n) (k : v ≤ x) (e : records B x ≤ s) : RootRange B s u v := by
  have l := t.nonempty.trans_le k
  have h := (Pieces.records_before w l).symm.trans t.starts
  refine ⟨h,t.nonempty,k.trans b.le,fun i => ?_⟩
  rcases lt_or_ge i x with y|y
  · exact (show B.BelowCol u i ↔ A.BelowCol u i from exists_congr fun _ => (w y).symm).trans (t.span i)
  exact iff_of_false (fun m => (record_above_root (interval o (.inr m) l y)).not_ge
    (e.trans_eq h.symm)) (fun z => (k.trans y).not_gt z.2)

theorem Replicas.before_last (t : Replicas A s y (L ++ [(x,x+1)]) (x+1))
    (w : A.Same B x) (o : B.Ordered) (b : x < B.n) (e : records B x < s) : Replicas B s y L x := by
  induction L generalizing y with
  | nil =>
    cases t with
    | cons => exact .nil e.ne
  | cons z L ih =>
    cases t with
    | cons k r =>
      have u := ih r
      have l : ∀ ⦃j V⦄, Replicas B s j V x → j ≤ x := by
        intro j V v
        generalize x = n at v ⊢
        induction v with
        | nil => exact le_rfl
        | cons h _ j => exact h.nonempty.le.trans j
      exact .cons (k.prefix w o b (l u) e.le) u

theorem terminal_prefix (o : A.Ordered) (o' : B.Ordered) (w : A.Same B x) (a : x < A.n) (b : x < B.n)
    (e : records B x < records A x) (l : f < x) (p : after A f < limit f m h)
    (v : rawStop A f m h = x+1) (r : records A x = mirror f m h) (t : rawRanges A f m h = L ++ [(x,x+1)]) :
    after B f < limit f m h ∧ rawRanges B f m h = L ∧ rawStop B f m h = x := by
  have g := (after_smaller w a b e l).trans p
  have k := raw_ranges o p
  rw [v,t] at k
  exact ⟨g,(raw_ranges o' g).unique (k.before_last w o' b (e.trans_eq r))⟩
end
end R5Z.Fee
