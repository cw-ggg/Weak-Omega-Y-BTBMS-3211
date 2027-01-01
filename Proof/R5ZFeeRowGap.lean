import R5ZFeeDegreeRow
/-! 在原生收费行中切出两个已知实位之间的开段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f n : ℕ} {g h H : Addr} {a b : Row} {U V W : List Row}

theorem row_pair (k : a ∈ rows A x) (l : b ∈ rows A x) (v : a.1 < b.1) :
    ∃ U V W, rows A x = U ++ a :: (V ++ b :: W) := by
  obtain ⟨U,X,e⟩ := List.append_of_mem k
  have p := rows_asc A x
  rw [e] at p l
  have w : b ∈ X := (List.mem_cons.mp ((List.mem_append.mp l).resolve_left
    (fun y => v.asymm ((List.pairwise_append.mp p).2.2 b y a List.mem_cons_self)))).resolve_left
      (fun t => v.ne (congrArg Prod.fst t.symm))
  obtain ⟨V,W,rfl⟩ := List.append_of_mem w
  exact ⟨_,_,_,e⟩

structure RowGap (A : Table) (x : ℕ) (a b : Row) (U V W : List Row) : Prop where
  first : Pays (col A x) a.1 a.2
  last : Pays (col A x) b.1 b.2
  step : a.1 < b.1
  earlier : ∀ y ∈ U, y.1 < a.1
  later : ∀ y ∈ W, b.1 < y.1
  gap : insideRows A x a.1 b.1 = V

theorem row_gap (e : rows A x = U ++ a :: (V ++ b :: W)) : RowGap A x a b U V W := by
  have p := rows_asc A x
  rw [e] at p
  obtain ⟨_,s,t⟩ := List.pairwise_append.mp p
  obtain ⟨u,v⟩ := List.pairwise_cons.mp s
  obtain ⟨_,f,g⟩ := List.pairwise_append.mp v
  have left (y : Row) (h : y ∈ U) : y.1 < a.1 := t _ h a List.mem_cons_self
  have right (y : Row) (h : y ∈ W) : b.1 < y.1 := (List.pairwise_cons.mp f).1 _ h
  refine ⟨mem_rows.mp (by rw [e];simp),mem_rows.mp (by rw [e];simp),
    u b (List.mem_append_right _ List.mem_cons_self),left,right,?_⟩
  let test (y : Row) := decide (a.1 < y.1 ∧ y.1 < b.1)
  have l : U.filter test = [] := List.filter_eq_nil_iff.mpr fun y h z =>
    (left _ h).asymm (of_decide_eq_true z).1
  have r : W.filter test = [] := List.filter_eq_nil_iff.mpr fun y h z =>
    (right _ h).asymm (of_decide_eq_true z).2
  have k : V.filter test = V := List.filter_eq_self.mpr fun y h =>
    decide_eq_true ⟨u y (List.mem_append_left _ h),g y h b List.mem_cons_self⟩
  have a0 : test a = false := by simp [test]
  have b0 : test b = false := by simp [test]
  change (rows A x).filter test = V
  rw [e,List.filter_append,l,List.nil_append,List.filter_cons_of_neg (by rw [a0];decide),
    List.filter_append,k,List.filter_cons_of_neg (by rw [b0];decide),r,List.append_nil]

theorem gap_later (e : rows A x = U ++ a :: (V ++ b :: W))
    (v : Pays (col A x) g m) (l : b.1 < g) : (g,m) ∈ W := by
  have h : (g,m) ∈ rows A x := mem_rows.mpr v
  have p := row_gap e
  rw [e] at h
  rcases List.mem_append.mp h with w|w
  · exact ((p.earlier _ w).asymm (p.step.trans l)).elim
  rcases List.mem_cons.mp w with rfl|w
  · exact (l.asymm p.step).elim
  rcases List.mem_append.mp w with k|k
  · rw [← p.gap] at k
    exact (l.asymm (inside_iff.mp k).2.2).elim
  exact (List.mem_cons.mp k).resolve_left (fun t => l.ne (congrArg Prod.fst t.symm))
end
end R5Z.Fee
