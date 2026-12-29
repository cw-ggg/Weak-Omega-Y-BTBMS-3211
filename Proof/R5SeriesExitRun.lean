import R5SeriesExitLoop
set_option autoImplicit false
namespace R5Series.Exit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable (u : Exit)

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
        simp [z,R5PointAnchor.bare,replace,fixed0,fixedCol,bump]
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
    (g0 : Good x) (cb : Clean p.below.entries)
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
  have ca : Clean c.entries := g0 c (List.getElem_mem _)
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
    exact u.donor_ne ca cb ((own e).resolve_left (not_not.mpr ((u.word_nil b).mp eq))) empty)]
  rw [← fixed _ _ _ _ _ ne,← loops _ _ _ _ _ _ (by omega) ca cb own]
  rfl
open R5PointAnchor (Spine)
variable (u : Exit)

theorem locate_eq {x : Expr} (g : Spine x) {k : ℕ} (pos : 0 < k) :
    locate (k+u.d) (u.word x) = (locate k x).map u.focus := by
  induction g generalizing k with
  | nil => rfl
  | @active x c v h _ ih =>
    rw [word,column,locate,locate,cols,List.length_map,
      show k+u.d+x.columns.length+1 = k+x.columns.length+1+u.d by omega,ih (by omega)]
    cases locate (k+x.columns.length+1) h with
    | none => simp [focus,pos,show 0 < k+u.d by omega]
    | some => rfl

theorem refine (c : Column) (v n : ℕ) (h : Expr) :
    TBMS.Floor.refine (u.cells c) (v+u.d)
      (List.replicate (if u.cells c = .nil then n+1 else n) (Raw.dropLast (u.word h))) =
    u.column (TBMS.Floor.refine c v
      (List.replicate (if c = .nil then n+1 else n) (Raw.dropLast h))) := by
  have t : Raw.dropLast (u.word h) = u.word (Raw.dropLast h) := by cases h <;> rfl
  have hr : TBMS.Floor.refine c v
      (List.replicate (if c = .nil then n+1 else n) (Raw.dropLast h)) ≠ .nil := by
    intro e
    have m := congrArg Column.entries e
    cases c <;> simp [Column.entries,TBMS.Floor.refine_entries] at m
  have eq (a : Column) (l : a ≠ .nil) : u.column a = u.cells a := by cases a <;> first | contradiction | rfl
  rw [eq _ hr,t]
  apply column_eq
  simp [TBMS.Floor.refine_entries,ents,cell]

private theorem nil_append (x : Expr) : Expr.nil.append x = x := by
  apply Scope.cols_inj; simp [Expr.columns_append,Expr.columns]

theorem run_eq {x : Expr} (g : Spine x) (ok : Good x) {k i n : ℕ} {a y : Expr}
    (l : i + a.columns.length = k+u.d) (ne : x ≠ .nil) (step : run k x n = some y) :
    run i (a.append (u.word x)) n = some (a.append (u.word y)) := by
  induction g generalizing k i a y with
  | nil => contradiction
  | @active x c v h spine ih =>
    obtain ⟨cl,gi⟩ := clean_end ok
    obtain ⟨_,_,_,o,_⟩ := gi
    have gh := ok_good o
    rw [word,column,Expr.append_snoc,run,Expr.columns_append,List.length_append,cols,List.length_map,
      show i+(a.columns.length+x.columns.length)+1 = k+x.columns.length+1+u.d by omega,
      locate_eq _ spine (by omega)]
    rw [run] at step
    cases e : locate (k+x.columns.length+1) h with
    | none =>
      rw [e] at step
      exact u.splice_eq ⟨v,k+x.columns.length+1,c,0,false⟩ ok cl l step
    | some p =>
      simp only [e] at step
      simp only [Option.map_some,focus,Nat.add_lt_add_iff_right]
      split at step
      · rename_i sp
        rw [if_pos sp]
        cases step
        rw [refine,word,Expr.append_snoc]
      rename_i no
      rw [if_neg no]
      split at step
      · rename_i up
        rw [if_pos up]
        obtain ⟨z,r,rfl⟩ := Option.map_eq_some_iff.mp step
        have m := ih gh (a := .nil) (i := k+x.columns.length+1+u.d) (by rfl)
          (by intro eq; simp [eq,locate] at e) r
        rw [nil_append,nil_append] at m
        rw [m,Option.map_some,word,column,Expr.append_snoc]
      · rename_i down
        rw [if_neg down]
        exact u.splice_eq (above p) ok (focus_clean (p:=p) gh e) l step

theorem transport {x y : Expr} (g : Spine x) (ok : Good x) (ne : x ≠ .nil) {a : Expr} (l : a.columns.length = u.d)
    {n : ℕ} (step : Raw.fs x n = some y) :
    Raw.fs (a.append (u.word x)) n = some (a.append (u.word y)) :=
  u.run_eq g ok (by simp [l]) ne step
end R5Series.Exit
