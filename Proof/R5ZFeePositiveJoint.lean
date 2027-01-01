import R5ZFeePositiveOrder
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
theorem joint {w : Expr} (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (t : SlotMax (code w) (q+d) q g) (u : secondRow < g) (z : (code w) publicRow 2 q)
    (p : Pairs (code w)) (a : EqualSorted (code w)) (l : LastPaid (code w) q m H) (v0 : 0 < H.deg)
    (miss : ¬ (code w) H q (q+d)) (abs : ∀ σ, Absorbed (fees σ (code w)).toSheet (code w) q (q+d) H)
    (k : H < h) (hit : (code w) h q (q+1)) :
    Review w q d j g ∧ (∀ σ, RankedHigh (fees σ (code w)) (code w) (priceStop (code w)) q d) := by
  have o := code_order w
  have s := relative head
  have y := adjacent_order s o p a
  have r := review head f t u (.inr z) (scan_iff.mpr y)
  refine ⟨r,?_⟩
  intro σ
  have ec := (closed_iff o).mpr y
  have rt := regular s o ec
  have sib := twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ)
  exact crossed o s f z t.bit u l v0 miss σ rt sib (abs σ) k hit

theorem public_joint {w : Expr} (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (t : SlotMax (code w) (q+d) q publicRow) (z : (code w) publicRow 2 q)
    (p : Pairs (code w)) (a : EqualSorted (code w)) (l : LastPaid (code w) q m H) (v0 : 0 < H.deg)
    (peak : PeakLate (code w) q (q+d) v publicRow) (k : H < h) (hit : (code w) h q (q+1)) :
    Review w q d j publicRow ∧ (∀ σ, RankedHigh (fees σ (code w)) (code w) (priceStop (code w)) q d) := by
  have o := code_order w
  have s := relative head
  refine joint head f t public_lt z p a l v0 ?_ (fun _ => public_absorbed o s (Table.lt z) peak _ _) k hit
  intro y
  have eq := le_antisymm (t.high y) (s.at_public o y (s.positive o y v0).1).1
  rw [eq] at v0;exact (Nat.lt_irrefl 0 v0)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
