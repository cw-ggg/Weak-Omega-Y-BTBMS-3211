import R5ZChainBillGap

/-! 供体的两头分别与本列前两头配对，故裸切只逐列搬运整份列式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table)
open R5ZChain.HZY R5ZChain.HZY.Segment
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {T : Table} {r j i : ℕ} {x z t : Cut} {c : Column} {α : Ordinal.{0}}

theorem Book.first (b : Book i j T r c α) : (startCol j).entries <+: c.entries := by
  induction b with
  | start => exact List.prefix_refl _
  | push _ _ _ _ _ _ _ ih => exact ih.trans (List.prefix_append _ _)

theorem donated (j : ℕ) :
    raise (j+1+1) 1 (Cap.price (j+1) j) = Cap.price (j+1+1) j := by
  change raise _ _ (.snoc .nil ((R5PointAnchor.bare (j+1+1)).snoc (j+1) .nil)) =
    .snoc .nil ((R5PointAnchor.bare (j+1+1+1)).snoc (j+1) .nil)
  simp [raise,raiseColumn,R5PointAnchor.bare,bump]

theorem none_left (b : Book i j T r c α) (l : 0 < j) : Payment.extra (Cap.prefixB j) c = [] := by
  obtain ⟨w,e⟩ := b.first
  cases j with
  | zero => omega
  | succ j =>
    have f : (Cap.prefixB (j+1)).columns[j+1]? = some (Cap.pair (j+1) j) := by
      rw [Cap.grow,Expr.columns,List.getElem?_append_right (by rw [Cap.size]),Cap.size,Nat.sub_self];rfl
    rw [Payment.extra,Cap.size,Nat.add_sub_cancel,f,← e]
    simp [startCol,Cap.pair,Column.entries,retain,donated,(TBMS.Native.cmp_eq_iff _ _).mpr rfl]

theorem repeats (b : Book i j T r c α) (l : 0 < j) (w : code z = blank j c) (n : ℕ) :
    (code (child z n)).columns = (Cap.prefixB j).columns ++ (List.range n).map
      (fun k => raiseColumn (j+1) k c) := by
  rw [chain w,TBMSY.Band.list_columns,none_left b l,Cap.size]
  apply congrArg ((Cap.prefixB j).columns ++ ·)
  refine List.map_congr_left (fun k _ => ?_)
  apply column_eq;rw [Payment.unit,TBMS.Geometry.entries_of_list,List.map_nil,List.append_nil]

theorem one (b : Book i j T r c α) (l : 0 < j) (w : code z = blank j c)
    (e : code t = (Cap.prefixB j).snoc c) : child z 1 = t := by
  apply R5PointAnchor.code_inj;apply Scope.cols_inj
  rw [repeats b l w,e,Expr.columns];simp [List.range_succ,fixedCol]

theorem zero (b : Book i j T r c α) (l : 0 < j) (w : code z = blank j c) : child z 0 = child C j := by
  apply R5PointAnchor.code_inj;apply Scope.cols_inj
  rw [repeats b l w];simp [Cap.prefixB]
end
end R5ZChainBill
