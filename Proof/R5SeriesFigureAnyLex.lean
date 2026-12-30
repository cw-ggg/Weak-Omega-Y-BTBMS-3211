import R5SeriesFigureAnyChild

/-! 双裸头与挨在它下面的单头在一般前缀中的字典序。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.All
open TBMS.Native
open R5PointAnchor (bare code)
open Grid (dbl)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open BTBMS (Forest)
variable {K j i N r m u v : ℕ} {p q : Data} {x y : Forest} {a b c : Column} {cs ds : List Column}

def prior (cs ds : List Column) : Prop := lexRun (cs.map columnCmp) ds = .lt

theorem prior_iff (p q : Data) : prior (cols p) (cols q) ↔ p.2 < q.2 := by
  rw [← R4Validity.lt_iff,ExprLt,TBMS.Native.cmp,expr_comparators];rfl

theorem rank_prior {x y : Cut} : R x < R y ↔ prior (code x).columns (code y).columns := by
  rw [R5PointAnchor.code_lt,ExprLt,TBMS.Native.cmp,expr_comparators];rfl

theorem prior.take (h : prior cs ds) (n : ℕ) :
    cs.take n = ds.take n ∨ prior (cs.take n) (ds.take n) := by
  induction n generalizing cs ds with
  | zero => exact .inl rfl
  | succ n ih =>
    cases cs with
    | nil => cases ds with
      | nil => exact .inl rfl
      | cons => exact .inr rfl
    | cons a cs =>
      cases ds with
      | nil => contradiction
      | cons b ds =>
        rw [List.take_succ_cons,List.take_succ_cons]
        rw [prior,List.map_cons,lexRun] at h
        cases e : columnCmp a b with
        | lt => exact .inr (by rw [prior,List.map_cons,lexRun,e])
        | gt => rw [e] at h;contradiction
        | eq =>
          obtain rfl := (columnCmp_eq_iff _ _).mp e
          rw [e] at h
          rcases ih h with t|t
          · exact .inl (congrArg (a :: ·) t)
          exact .inr (by rw [prior,List.map_cons,lexRun,e];exact t)

theorem prior.prepend (h : prior cs ds) (xs : List Column) : prior (xs ++ cs) (xs ++ ds) := by
  induction xs with
  | nil => exact h
  | cons c l ih =>
    rw [List.cons_append,List.cons_append,prior,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl]
    exact ih

theorem split (e : cs[i]? = some a) : cs = cs.take i ++ a :: cs.drop (i+1) := by
  have t := List.take_append_drop i cs
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp e).1,
    (List.getElem?_eq_some_iff.mp e).2] at t
  exact t.symm

theorem before (h : cs.take i = ds.take i) (l : cs[i]? = some a) (r : ds[i]? = some b)
    (v : columnCmp a b = .lt) : prior cs ds := by
  rw [split l,split r,h]
  apply prior.prepend;rw [prior,List.map_cons,lexRun,v]

theorem column_lt (h : r < u ∨ r = u ∧ m < v) : columnCmp (dbl r m) (dbl u v) = .lt := by
  rcases h with h|⟨rfl,h⟩
  · simp [columnCmp,column_comparators,Grid.dbl,bare,Column.entries,lexRun,entryCmp,
      Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]
  simp [columnCmp,column_comparators,Grid.dbl,bare,Column.entries,lexRun,entryCmp,
    Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h),(cmp_eq_iff _ _).mpr rfl]

theorem below_bare (h : r < u) (m : ℕ) : columnCmp (dbl r m) (bare (u+1)) = .lt := by
  simp [columnCmp,column_comparators,Grid.dbl,bare,Column.entries,lexRun,entryCmp,
    Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]

theorem below_triple (h : r ≤ 2) (l : m ≤ 2) :
    columnCmp (dbl r m) (R5PointAnchor.band 3 3) = .lt := by
  have e : R5PointAnchor.band 3 3 = (dbl 2 2).snoc 3 .nil := rfl
  rcases h.eq_or_lt with rfl|h
  · rcases l.eq_or_lt with rfl|l
    · rfl
    simp [e,columnCmp,column_comparators,Grid.dbl,bare,Column.entries,lexRun,entryCmp,
      Nat.compare_eq_lt.mpr (Nat.succ_lt_succ l),(cmp_eq_iff _ _).mpr rfl]
  simp [e,columnCmp,column_comparators,Grid.dbl,bare,Column.entries,lexRun,entryCmp,
    Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]

theorem cols_inj (e : cols p = cols q) : p.2 = q.2 :=
  R4Validity.enc_injective (TBMSY.BTBMS.NER.Raw.Scope.cols_inj e)

theorem cut_le (h : p.2 ≤ q.2) (n : ℕ) : (cut p n).2 ≤ (cut q n).2 := by
  rcases h.eq_or_lt with d|d
  · exact (congrArg (fun x => Project.cutB x n) d).le
  rcases ((prior_iff p q).mpr d).take n with e|e
  · apply Eq.le;apply cols_inj;rw [cols_cut,cols_cut,e]
  exact ((prior_iff _ _).mp (by rw [cols_cut,cols_cut];exact e)).le

end R5Series.Figure.All
