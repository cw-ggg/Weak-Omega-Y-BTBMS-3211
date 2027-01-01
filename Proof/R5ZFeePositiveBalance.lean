import R5ZFeePositiveReal
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α}

/-- 在共同前账下，实际余列不超过预报，恰好等价于旧末费没有上涨。 -/
theorem residual (o : A.Ordered) (f : FirstFrom A 2 q d j) (a : A g q (q+d))
    (l : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (u : Absorbed R.toSheet A q (q+d) H) {c : Letter α} {D : List (Slot α)}
    (old : R.owed q m H = mark m c :: D) (k : ∀ s ∈ R.owed (q+d) m H, (ofLex s).1 < q) :
    face R A q (q+d) < credit (reduce (before R.toSheet A q H)) [c] ∧
    (tailAt R A q (q+d) ≤ Physical.scan (face R A q (q+d)) [] (total R A q) ↔
      R.owed (q+d) m H ≤ R.owed q m H) := by
  obtain ⟨h,P,left,right⟩ := balance (R:=R) (over_root f.over).1 (.inr ⟨_,a⟩) u l (returned o f l n)
    (by rw [Receipts.final,if_neg t.ne',old]) (by rw [Receipts.final,if_neg t.ne'];exact k)
  exact ⟨h,by rw [left,right,(credit_strict _).le_iff_le,Receipts.final,Receipts.final,if_neg t.ne',if_neg t.ne']⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
