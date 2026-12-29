import R5PointAnchorLoop
set_option autoImplicit false
namespace R5PointAnchor.Move
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable (u : Move)

theorem fixed (k : ℕ) (f : List Column) (a x : Expr) (ne : x ≠ .nil) :
    replace 0 0 (f.map u.column) k (a.append (u.word x)) = a.append (u.word (replace 0 0 f k x)) := by
  cases x with
  | nil => contradiction
  | snoc x c =>
    rw [word,Expr.append_snoc]
    cases k with
    | zero =>
      rw [replace,replace,fixed0,fixed0,Expr.columns_append,cols,listedWord,List.map_append]
      apply Scope.cols_inj
      simp [TBMSY.Band.list_columns,Expr.columns_append]
    | succ k =>
      cases c with
      | nil =>
        rw [column,replace,word,column]
        rcases u.ok with e|⟨p,l,e⟩
        · rw [e,replace,fixed0,fixed0]; rfl
        · simp [e,replace,fixed0,fixedCol,bump]
      | snoc c v h =>
        rw [column,replace,replace,word,column,fixed0,fixed0,fixedCol,fixedCol]
        by_cases b : h = .nil
        · subst h; simp [word,replace,bump]
        have ih := fixed k f .nil h b
        have no (x : Expr) : Expr.nil.append x = x := by
          apply Scope.cols_inj; simp [Expr.columns_append,Expr.columns]
        rw [no,no] at ih
        simp [ih,bump]

theorem splice_eq {k i n : ℕ} {a x y : Expr} (p : Focus)
    (l : i + a.columns.length = k+u.d) (step : splice k x p n = some y) :
    splice i (a.append (u.word x)) (u.focus p) n = some (a.append (u.word y)) := by
  unfold splice at step ⊢
  split at step
  · contradiction
  rename_i g
  simp only [focus,Expr.columns_append,cols,List.length_append,List.length_map]
  rw [if_neg (by omega)]
  have t : p.root+u.d-i = a.columns.length + (p.root-k) := by omega
  have t' : p.root+u.d-i-1 = a.columns.length + (p.root-k-1) := by omega
  have h : p.root-k-1 < x.columns.length := by omega
  rw [t',List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,t,List.drop_append,
    List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left,← List.map_drop,← listedWord]
  rw [List.getElem?_eq_getElem h,Option.getD_some] at step
  let c := x.columns[p.root-k-1]
  let b := Expr.ofColumns (x.columns.drop (p.root-k))
  change (if 0 < n ∧ b = .nil ∧ donor p c = [] then none else
    some (replace 0 0 (loop p b (donor p c) 0 n) p.level x)) = some y at step
  split at step
  · contradiction
  rename_i guard
  cases step
  have own (e : 0 < n) : b ≠ .nil ∨ donor p c ≠ [] := by tauto
  have ne : x ≠ .nil := by intro e; simp [e,Expr.columns] at h
  rw [if_neg (by
    rintro ⟨e,eq,empty⟩
    exact u.donor_ne ((own e).resolve_left (not_not.mpr ((u.word_nil b).mp eq))) empty)]
  rw [← fixed _ _ _ _ _ ne,← loops _ _ _ _ _ _ own]
  rfl
end R5PointAnchor.Move
