import R5WHistoryPhysical
import R5WModelReviewGap
import R5WModelReviewModel

/-! All entries of the same visible layer respect an intervening empty root. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WModelReview
open OneY.PairPTO.ACA R5WCode R5WInternal R5WHistory
open OmegaY.PTO.Gap Thin Reduct Encodable R4Validity
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
  {R : RawModel W} {u b x t j k r : N}

theorem no_cross (layer : Layer R u b x) (endAt : t < len R x)
    (before : j < t) (empty : len R (get R x j) = R.zero)
    (parent : Parent R (get R x t) k r) (same : b ≤ r) : j ≤ r := by
  by_contra! l
  obtain ⟨row,conv,_⟩ := layer.2 t endAt (same.trans (l.trans before).le)
  obtain ⟨p,lt,par,_,ancestor,_⟩ := row.2.2 k parent.1
  obtain rfl := R.succ_injective (par.2.symm.trans parent.2)
  obtain ⟨_,_,hit,_⟩ := conv _ lt same ancestor j before l
  exact (hit.1.trans_eq empty).false

/-- Root-layer version, with no standardness assumption on the code or indices. -/
theorem barrier (ok : Inspect R x) (endAt : t < len R x) (before : j < t)
    (empty : len R (get R x j) = R.zero) (parent : Parent R (get R x t) k r) : j ≤ r :=
  no_cross ok.root endAt before empty parent (by rw [R.z]; exact R.M.zero r)

theorem inspect_rejects : ¬ Inspect StdM (encode (enc gap)) := by
  intro ok
  apply (by decide : ¬(1 : Nat) ≤ 0)
  refine barrier (j := 1) (t := 2) (k := 0) ok ?_ (by decide) ?_ ?_
  · rw [len_expr,columns]; decide
  · rw [get_std,cells_expr,columns]
    change len StdM (encode (col [])) = _
    rw [len_col,entries]; rfl
  rw [get_std,cells_expr,columns]
  change Parent StdM (encode (col [(0,BTBMS.Tree.empty)])) 0 0
  rw [Parent,len_col,get_std,cells_col,entries]
  exact ⟨by decide,StdM.left_pair _ _⟩

variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {A : RawModel (Tests V)} {m : ℕ}
  {D : Decoder m} {Q : Extra m} {d h : Num V → Num V}

/-- The barrier holds after every successful internal step as well as at the
reconstructed endpoints. -/
theorem Column.inspect (col : Column A H D ((physicalAudit m).and Q) d h) (i : Num V) :
    Inspect A (d i) ∧ ∀ j < time A (h i), Inspect A (state A m (h i) (A.S j)) :=
  ⟨(col.book.finalCheck i).1,fun j l => (col.book.next i j l).2.2.2.2.1.1⟩
end R5WModelReview
