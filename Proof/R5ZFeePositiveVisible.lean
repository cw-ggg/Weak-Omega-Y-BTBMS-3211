import R5ZFeePositiveLocal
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
/-- 只检查以 q 为根、截至 n 的底树。 -/
def OpenAt (A : Table) (q n : ℕ) := ∀ ⦃f m h⦄, Inside A q f → f ≤ n → Issuer A f m h →
    A secondRow f (f+1)

theorem visible (o : A.Ordered) (a : OpenAt A q n) (k : i ≤ n) :
    shown A q i ↔ A.BelowCol q i ∧ A publicRow 2 i := by
  refine ⟨fun t => ⟨t.1,t.2.1⟩,?_⟩
  rintro ⟨b,z⟩
  rw [visible_iff o b]
  refine ⟨z,fun t => ?_,?_⟩
  · obtain ⟨_,_,h,_⟩ := omission o (Table.bound z) (Nat.zero_le q |>.trans_lt b.left) t
    exact no_second o t (a (.inr b) k h)
  intro f w l u
  have t : Inside A q f := w.eq_or_lt.elim Or.inl (fun r => .inr (b.chain u r))
  cases e : principal A f with
  | none => rw [priceStop,e];exact l
  | some y =>
    obtain ⟨m,h⟩ := y
    rw [price_stop_second (a t (l.le.trans k) (principal_iff.mp e))];exact l

def QuietAt (A : Table) (q n : ℕ) := ∀ ⦃i⦄, A.BelowCol q i → i ≤ n → A publicRow 2 i → LocalZero A i

theorem inspect (s : Anchors A) (o : A.Ordered) (t : Anchors B) (p : B.Ordered)
    (e : A.Same B x) (a : OpenAt A q x) (b : OpenAt B q x) (c : QuietAt A q x) (d' : QuietAt B q x)
    (σ τ : Atlas) : Check uniform σ τ A B q x := by
  refine ⟨⟨fun ⦃_⦄ l u => (c u.1 l u.2.1).billed s o u.2.1 σ⟩,
    ⟨fun ⦃_⦄ l u => (d' u.1 l u.2.1).billed t p u.2.1 τ⟩,?_⟩
  intro i k
  rw [visible o a k.le,visible p b k.le]
  exact and_congr (exists_congr fun _ => e k) (e k)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
