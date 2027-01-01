import R5ZFeePositiveWitness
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
variable (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (k : Issuer A x m H)
  (u : A secondRow x (x+1)) (σ : Atlas)
local notation "R" => fees σ A
include z k u

theorem old_value : (R).old A x (low H m) = lowFee (H.deg-1) (Pieces.high m) := by
  have p := k.last.paid
  have v := (owner_low p.1 k.positive).2.2.1
  have w : main A x (low H m) = some H := main_some.mpr ⟨issued_here p k.positive,
    fun _ y => k.last.high y.1.1⟩
  have e : (R).plus x := price_child A z k u
  rw [Sheet.old,v,cover_some.mpr ⟨k.direct,.inl rfl⟩]
  simp only [Sheet.issue,w,if_pos (Or.inr e : Continued A x H ∨ (R).plus x),v]
  rfl

include s o
theorem two_rows (rows2 : (FeeStar.rows A x).filter (overRow secondRow) = [(low H m,m),(H,m)]) :
    published R A (priceStop A) secondRow x =
      credit [mark m (lowFee (H.deg-1) (Pieces.high m))] ((R).owed x m H) := by
  have t : StrongChild A (R).plus := price_child A
  obtain ⟨U,r⟩ := trace_exists (A.fits x) (secondRow < ·) x
  have v : ∀ a : Row, a ∈ [(low H m,m),(H,m)] ↔ secondRow < a.1 ∧ Pays (col A x) a.1 a.2 := by
    intro a;rw [←rows2,List.mem_filter,mem_rows,overRow,decide_eq_true_eq,and_comm]
  have p := k.last.paid.1
  have w := owner_low p k.positive
  have m0 : ¬ LastPaid A x m (low H m) := fun l => w.2.1.not_ge (l.high p)
  have y : [(low H m,m),(H,m)].Pairwise Asc := by simp [Asc,w.2.1]
  rw [t.ordinary s o (.inr z) u,aboveBare,later_charge _ r,
    pay_split R k.last r (s.positive o p k.positive).1 _ (trace_rows r y v) y v]
  simp only [account,List.flatMap_cons,List.flatMap_nil,posted,if_neg m0,if_pos k.last,
    Sheet.nominal,if_pos w.2.2.2,old_value z k u σ,if_neg k.positive.ne',ending,
    List.map_singleton,List.map_nil,List.append_nil]
  rfl
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
