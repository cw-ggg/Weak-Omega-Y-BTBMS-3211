import R5ZPhysCap

/-! 真正需要新检查的纯次上界仅在紧前第一父的首槽，且可以一次有限比较判定。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc code code_order snoc len)
open OmegaY.Expansion.Dynamics (Expr)
variable {E : Forest} {c : ColAddr} {S : Stack} {j : ℕ} {a : Key}
  {low : ℕ → Addr → Key} {s : Expr} {w : 0 < len s}

theorem shorten_pure (e : a < pureFee j) : a < pureFee (a.cols.length+1) := by
  cases a with
  | node U =>
    induction U generalizing j with
    | nil => rfl
    | cons v U ih =>
      cases j with
      | zero => exact absurd e (show ¬ (Tree.node (v :: U) : Key) < pureFee 0 from fun h => Ordering.noConfusion (show Ordering.gt = Ordering.lt from h))
      | succ j =>
        change Tree.cmpCols keyLabelCmp (v :: U) (List.replicate (j+1) duo) = .lt at e
        change Tree.cmpCols keyLabelCmp (v :: U) (List.replicate (U.length+1+1) duo) = .lt
        rw [List.replicate_succ,Tree.cmpCols] at e ⊢
        cases k : Tree.cmpCol keyLabelCmp v duo <;> rw [k] at e
        · rfl
        · exact ih (j := j) e
        exact Ordering.noConfusion (show Ordering.gt = Ordering.lt from e)

def freshTest (z : ℕ) (R : Row Key) : Bool :=
  match R with
  | [] => true
  | (p,a) :: _ => decide (p+1 = z → a < pureFee (a.cols.length+1))

theorem fresh_iff : freshTest (c.num 0) (row E c) = true ↔ Fresh E c := by
  unfold Fresh
  simp only [← parent_row,PhysBT.parent]
  cases row E c with
  | nil => simp [freshTest]
  | cons v T =>
    obtain ⟨q,a⟩ := v
    rw [freshTest,decide_eq_true_eq]
    constructor
    · intro h p u eq i b D e
      obtain rfl := (show some q = some p from u).symm |> Option.some.inj
      cases e
      exact ⟨_,h eq⟩
    intro h e
    obtain ⟨j,t⟩ := h (q := q) rfl e rfl
    exact shorten_pure t

theorem append_checked (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) (nominal low) S)
    (caps : Caps S) (t : freshTest (c.num 0) (row E c) = true)
    (check : Checks (code s) (nominal low) S E c) :
    ∃! m, Output s w (nominal low) (tokens (row E c)) m ∧
      Previous (code (snoc s w m)) (nominal low) (S ++ [raw E c]) ∧ Caps (S ++ [raw E c]) := by
  have bound := native_graded std atS caps (fresh_iff.mp t)
  obtain ⟨m,⟨u,v⟩,_⟩ := append_local w std atS width old (nominal_full low) bound check
  exact ⟨m,⟨u,v,caps.append atS bound⟩,fun _ d => d.1.unique u⟩

end R5Z.Phys
