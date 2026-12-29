import R5PointAnchorSplice
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

inductive Spine : Expr → Prop
  | nil : Spine .nil
  | active (x : Expr) (c : Column) (v : ℕ) {h : Expr} : Spine h → Spine (x.snoc (c.snoc v h))

theorem spine_stop {e : BTBMS.Forest} {s : BTBMS.Scan.StopData} (h : BTBMS.Scan.stopData e = some s)
    (j : ℕ) (l : j ≤ s.depth) : Spine (R4Validity.enc (BTBMS.skipLayers e j)) := by
  rcases l.eq_or_lt with rfl|lt
  · obtain ⟨cs,t,_⟩ := R4Validity.at_stop h
    rw [t,R4Validity.enc_snoc,R4Validity.col_snoc,R4Validity.enc_empty]
    exact .active _ _ _ .nil
  · obtain ⟨cs,c,p,t,_⟩ := R4Validity.frame h lt
    rw [t,R4Validity.enc_snoc,R4Validity.col_snoc]
    exact .active _ _ _ (spine_stop h _ lt)
termination_by s.depth-j

theorem spine_std {e : BTBMS.Forest} (a : BTBMS.IsStd e) (ne : e ≠ .empty)
    (h : e.cols.getLast? ≠ some []) : Spine (R4Validity.enc e) := by
  have ok := BTBMS.Closure.std_inL a
  obtain ⟨k,t⟩ := Option.isSome_iff_exists.mp (BTBMS.Scan.stepKind_isSome ne ok.1 ok.2.1)
  obtain ⟨_,l⟩ := Option.isSome_iff_exists.mp (BTBMS.Scan.stopData_of_stepKind t (by
    rintro rfl; exact h ((BTBMS.Scan.stepKind_deletion_iff e).mp t)))
  exact spine_stop l 0 (Nat.zero_le _)

namespace Move
variable (u : Move)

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

theorem run_eq {x : Expr} (g : Spine x) {k i n : ℕ} {a y : Expr}
    (l : i + a.columns.length = k+u.d) (ne : x ≠ .nil) (step : run k x n = some y) :
    run i (a.append (u.word x)) n = some (a.append (u.word y)) := by
  induction g generalizing k i a y with
  | nil => contradiction
  | @active x c v h spine ih =>
    rw [word,column,Expr.append_snoc,run,Expr.columns_append,List.length_append,cols,List.length_map,
      show i+(a.columns.length+x.columns.length)+1 = k+x.columns.length+1+u.d by omega,
      locate_eq _ spine (by omega)]
    rw [run] at step
    cases e : locate (k+x.columns.length+1) h with
    | none =>
      rw [e] at step
      exact u.splice_eq ⟨v,k+x.columns.length+1,c,0,false⟩ l step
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
        have m := ih (a := .nil) (i := k+x.columns.length+1+u.d) (by rfl)
          (by intro eq; simp [eq,locate] at e) r
        rw [nil_append,nil_append] at m
        rw [m,Option.map_some,word,column,Expr.append_snoc]
      · rename_i down
        rw [if_neg down]
        exact u.splice_eq (above p) l step

theorem transport {x y : Expr} (g : Spine x) (ne : x ≠ .nil) {a : Expr} (l : a.columns.length = u.d)
    {n : ℕ} (step : Raw.fs x n = some y) :
    Raw.fs (a.append (u.word x)) n = some (a.append (u.word y)) :=
  u.run_eq g (by simp [l]) ne step
end Move
end R5PointAnchor
