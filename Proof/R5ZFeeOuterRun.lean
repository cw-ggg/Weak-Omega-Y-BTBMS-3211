import R5ZFeeOuterHead
/-! 可执行的相对返回判据。输入只需严格记录列和一组同截面根，允许只列最大根。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr Generated)
variable {A : Table} {q p d : ℕ}

abbrev Data := List (List Item)

def test (rows : Data) (p d : ℕ) : Bool :=
  decide (rows.drop (p+d+1) < (rows.drop (p+1)).map (List.map (moved p d)))

def run (rows : Data) (cuts : List (ℕ × ℕ)) := cuts.all (fun z => test rows z.1 z.2)

structure Rows (A : Table) (rows : Data) : Prop where
  width : rows.length = A.n
  sorted : ∀ i (t : i < rows.length), rows[i].Pairwise (· > ·)
  reads : ∀ i (t : i < rows.length) j g, entry j g ∈ rows[i] ↔ OY.RecAt (col A i) g j

structure Cuts (A : Table) (q : ℕ) (cuts : List (ℕ × ℕ)) : Prop where
  valid : ∀ p d, (p,d) ∈ cuts → q ≤ p ∧ 0 < d ∧ p+d < A.n ∧ A.Return p (p+d)
  covers : ∀ p d, q ≤ p → p+d < A.n → OY.LastReturn A p (p+d) → (p,d) ∈ cuts

variable {rows : Data} {cuts : List (ℕ × ℕ)}

theorem Rows.drop (r : Rows A rows) (p : ℕ) : rows.drop (p+1) = after A p := by
  refine List.ext_getElem (by rw [List.length_drop,after_len,r.width]) ?_
  intro i _ _
  rw [List.getElem_drop,real]
  apply (r.sorted _ _).eq_of_mem_iff (Outer.sorted _ _)
  intro a
  rw [has];exact r.reads _ _ (ofLex a).1 (ofLex a).2

theorem test_iff (r : Rows A rows) (o : A.Ordered) (z : A.Return p (p+d))
    (u : 0 < d) (b : p+d < A.n) : test rows p d = true ↔ ∀ j, ¬ A.Over p d j := by
  rw [test,decide_eq_true_eq,r.drop,r.drop,anchor o z u b];rfl

theorem run_iff (r : Rows A rows) (c : Cuts A q cuts) (o : A.Ordered) :
    run rows cuts = true ↔ Failure.Local A q := by
  rw [run,List.all_eq_true]
  constructor
  · intro h
    apply (local_iff o).mpr
    intro p d l t z
    have f := h _ (c.covers _ _ l t z)
    have e := z.earlier
    have u : 0 < d := by omega
    exact (anchor o z.eq.symm u t).mp ((test_iff r o z.eq.symm u t).mp f)
  rintro h ⟨p,d⟩ m
  obtain ⟨l,u,t,z⟩ := c.valid _ _ m
  exact (test_iff r o z u t).mpr fun _ => h l

theorem run_generated (s : Expr) (r : Rows (code s) rows) (c : Cuts (code s) 0 cuts) :
    run rows cuts = true ↔ Generated s := (run_iff r c (code_order _)).trans (Failure.local_zero s)

end R5Z.Outer
