import R4SearchNative

/-! A strict comparison at the first rewritten letter persists through every
    later append, including the first seam of an arbitrary final expansion. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open KCheck.UnderK.Second
open LetterHeight (Row letters physical survivors Good Legal entry)

variable {X : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v : List Letter}
  {a z : Letter} {b : Expr}

def Safe (X : Segment) (b : Expr) (x : Nat) (Q : Row) : Prop :=
  ∀ (t : Row) (body : List Column),
    ExprLt (Expr.ofColumns (b.columns ++ physical x (Q ++ t) :: body)) X.val

theorem Safe.extend (h : Safe X b x P) (pre : P <+: Q) : Safe X b x Q := by
  obtain ⟨t,rfl⟩ := pre
  intro r body
  rw [List.append_assoc]
  exact h (t ++ r) body

theorem cmp_skip (P s t : Row) (x : Nat) :
    columnCmp (physical x (P ++ s)) (physical x (P ++ t)) =
      columnCmp (physical x s) (physical x t) := by
  induction P with
  | nil => rfl
  | cons h P ih =>
    rw [← ih]
    simp only [List.cons_append,columnCmp,column_comparators,LetterHeight.entries_physical,
      List.map_cons,lexRun,entryCmp,compare_eq_iff_eq.mpr (rfl : (entry x h).1 = _),
      (cmp_eq_iff _ _).mpr (rfl : (entry x h).2 = _)]

theorem cmp_lower (P s t : Row) (y : Nat) (ha : Legal x a) (hz : Legal x z) (lt : z < a) :
    columnCmp (physical x (P ++ (y,z)::s)) (physical x (P ++ (y,a)::t)) = .lt := by
  rw [cmp_skip]
  simp only [columnCmp,column_comparators,LetterHeight.entries_physical,List.map_cons,
    lexRun,entryCmp,entry,compare_eq_iff_eq.mpr (rfl : y+1 = _),LetterHeight.cmp_height hz ha,
    compare_lt_iff_lt.mpr lt]

theorem safe_write (e : X.val = b.snoc (physical x s)) (rs : Readable x s) (hi : i < s.length)
    (ne : v ≠ []) (ok : ∀ z ∈ v, z < s[i].2 ∧ Valid x z) :
    Safe X b x (writeRow (s.take i) s[i].1 v) := by
  obtain ⟨z,w,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨lt,hz⟩ := ok z List.mem_cons_self
  have ha := rs.good _ (List.getElem_mem hi)
  have es : s = s.take i ++ (s[i].1,s[i].2) :: s.drop (i+1) := by
    simpa only [List.drop_eq_getElem_cons hi,Prod.mk.eta] using (List.take_append_drop i s).symm
  intro r body
  rw [e,Expr.ofColumns,List.foldl_append,show b.columns.foldl Expr.snoc .nil = b from Trim.recover b,
    List.foldl_cons]
  apply lt_after_prefix
  conv_lhs => rhs; arg 2; rw [es]
  rw [writeRow,List.append_assoc,List.map_cons,List.cons_append]
  exact cmp_lower _ _ _ _ ha hz lt

#print axioms safe_write
end WeakE.Cover.Search
