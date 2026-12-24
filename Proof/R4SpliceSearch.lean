import R4Splice
import R4SearchInterface

/-! Adapter from the physical §4 search to the §5 cut. -/
set_option autoImplicit false
namespace R4Splice
open TBMS.Native TBMSY.BTBMS.NER LetterHeight LetterBridge
open WeakE (Segment prior)
open WeakE.Cover (MakeCut)

variable {D x c : Nat} {X : Segment} {base : Expr} {Q : Row} {β : List Letter}

/-- Recover the old final column from an indexwise prefix certificate. -/
theorem snoc_of_keep (width : X.val.columns.length = x+1) (size : base.columns.length = x)
    (keep : ∀ i, i < x → base.columns[i]? = X.val.columns[i]?) :
    ∃ last, X.val = base.snoc last := by
  have first : base.columns = X.val.columns.take x := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    split
    · exact keep i (by omega)
    · exact List.getElem?_eq_none (by omega)
  have hx : x < X.val.columns.length := by omega
  refine ⟨X.val.columns[x],?_⟩
  have eq : X.val.columns = (base.snoc X.val.columns[x]).columns := by
    rw [Expr.columns, first, ← List.take_succ_eq_append_getElem hx, ← width, List.take_length]
  have h := congrArg Expr.ofColumns eq
  rw [KCheck.UnderK.Second.Trim.recover, KCheck.UnderK.Second.Trim.recover] at h
  exact h

/-- A comparison stable under arbitrary labelled extensions bounds the bare
control too. Apply it to a single bottom letter at the same parent. -/
theorem bare_lt_of_safe (safe : ∀ (t : Row) (body : List Column),
    ExprLt (Expr.ofColumns (base.columns ++ physical x (Q ++ t) :: body)) X.val) (c : Nat) :
    ExprLt (bare base x c Q) X.val := by
  have upper := safe [(c,⊥)] []
  rw [Expr.ofColumns, List.foldl_append,
    show base.columns.foldl Expr.snoc .nil = base from KCheck.UnderK.Second.Trim.recover _,
    List.foldl_cons, List.foldl_nil, physical_snoc] at upper
  refine _root_.trans ?_ upper
  apply lt_after_prefix base []
  rw [columnCmp, column_comparators, Column.entries, Column.entries, entry_prefix]
  simp only [List.map_cons, lexRun, entryCmp, compare_eq_iff_eq.mpr (rfl : c+1 = _)]
  rfl

/-- The `Request` quantifier and the tail in `Search.Low` are both on `X`. -/
theorem prepared_of_search (width : X.val.columns.length = x+1)
    (h : WeakE.Cover.Search.Prepared D X x c β base Q) : Prepared D X x c β := by
  obtain ⟨last,orig⟩ := snoc_of_keep width h.size h.keep
  refine ⟨base,last,Q,orig,h.read,h.last,?_,h.path,bare_lt_of_safe h.safe c⟩
  intro p q hp bd lt reach
  obtain ⟨j,_,head,tail⟩ := h.low p q ⟨hp,bd,lt,reach⟩
  exact ⟨j,head,tail⟩

theorem prepare_of_search (h : WeakE.Cover.Search.CanPrepare D) : Prepare D := by
  intro X x c β shape width left ctrl
  obtain ⟨b,Q,ready⟩ := h X x c β shape width left ctrl
  exact prepared_of_search width ready

theorem makeCut_of_search (h : WeakE.Cover.Search.CanPrepare D) : MakeCut D :=
  makeCut (prepare_of_search h)

theorem window_of_search [IsWellOrder Segment prior]
    (h : ∀ D : Nat, 0 < D → WeakE.Cover.Search.CanPrepare D) :
    OmegaY.PTO.omegaType ≤ WeakE.rank WeakE.stack ∧
      WeakE.rank WeakE.stack < WeakE.rank WeakE.first ∧
      WeakE.rank WeakE.first < WeakE.rank WeakE.topPoint :=
  WeakE.Cover.window fun D hd => makeCut_of_search (h D hd)

#print axioms snoc_of_keep
#print axioms bare_lt_of_safe
#print axioms prepared_of_search
#print axioms prepare_of_search
#print axioms makeCut_of_search
#print axioms window_of_search
end R4Splice
