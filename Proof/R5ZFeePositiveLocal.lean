import R5ZFeePositiveExamples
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
/-- 只查本列、实际供价的直接孩子及可能接收末付的下一列。 -/
structure LocalZero (A : Table) (x : ℕ) : Prop where
  here : ∀ ⦃h i⦄, A h i x → h.deg = 0
  old : ∀ ⦃h i f g⦄, A h i x → Scope A h.q f x → ¬ Issued A f h g
  next : ∀ ⦃h i g⦄, LastPaid A x i h → OY.Direct A h.q (x+1) → ¬ Issued A (x+1) h g

theorem LocalZero.plain (l : LocalZero A x) (σ : Atlas) : Active.Plain (fees σ A) A x := by
  have main0 ⦃h i f⦄ (a : A h i x) (w : Scope A h.q f x) : main A f h = none := by
    cases e : main A f h with
    | none => rfl
    | some g => exact (l.old a w (main_some.mp e).1).elim
  constructor
  · intro i h a
    rw [Sheet.nominal,if_pos (l.here a),Sheet.old]
    cases e : cover A h.q x with
    | none => rfl
    | some f => simp only [Sheet.issue,main0 a (cover_some.mp e)]
  intro i h a
  rw [Receipts.final,if_pos (l.here a.paid.1),Sheet.settleLow]
  cases e : cover A h.q x with
  | none => rfl
  | some f =>
    have b := main0 a.paid.1 (cover_some.mp e)
    by_cases t : OY.Direct A h.q (x+1)
    · have n : main A (x+1) h = none := by
        cases y : main A (x+1) h with
        | none => rfl
        | some g => exact (l.next a t (main_some.mp y).1).elim
      simp [Sheet.issue,b,n,t]
    simp [Sheet.issue,b,t]

theorem LocalZero.none (l : LocalZero A x) : principal A x = none := by
  cases e : principal A x with
  | none => rfl
  | some y =>
    obtain ⟨m,h⟩ := y
    have k := principal_iff.mp e
    exact (k.positive.ne' (l.here k.last.paid.1)).elim

theorem LocalZero.billed (l : LocalZero A x) (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (σ : Atlas) : BilledAt uniform σ A x := by
  refine ⟨z,?_⟩
  have eq : rankedFees (fees σ A) A (priceStop A) x =
      (((parents A x).drop 2).map (positionOf A)).map fun m => mark m (pureFee 0) := by
    rw [rankedFees,published,l.none]
    change rendered A x (laterCharge _ _ _ _) = _
    rw [(l.plain σ).over_rows,rendered,←rows_parents,←List.map_drop,s.remove o z,List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro a v
    obtain ⟨k,t⟩ := List.mem_filter.mp v
    have u := (s.supplied o z (mem_rows.mp k).1 (of_decide_eq_true t)).2
    simp only [Function.comp_apply,rankSlot,mark,ofLex_toLex,name_index u]
    rfl
  rw [eq];exact singles _

theorem from_flat (a : Active.Flat A (x+1)) : LocalZero A x := by
  refine ⟨fun ⦃_ _⦄ y => a (Nat.le_succ _) y,?_,?_⟩
  · intro h i f g _ c u
    have w := c.2.elim Eq.le (fun t => t.left.le)
    exact u.2.1.ne' (a (by omega) u.1.1)
  intro h i g _ _ u;exact u.2.1.ne' (a le_rfl u.1.1)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
