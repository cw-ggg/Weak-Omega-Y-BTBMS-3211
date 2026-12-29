import R5PointAnchorRow
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
open scoped Ordinal

noncomputable def piece (n : ℕ) : List Column :=
  [bare (3+n*3), raiseColumn 1 ((n+1)*3) high,band (1+(n+1)*3) 2]

theorem blocks_succ (cs : List Column) (q : Column) (w j n : ℕ) :
    blocks cs q w j (n+1) = blocks cs q w j n ++
      raiseColumn 1 ((j+n)*w) q :: cs.map (raiseColumn 1 ((j+n+1)*w)) := by
  induction n generalizing j with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,ih,blocks,show j+1+n=j+(n+1) by omega]
    simp [List.append_assoc]

theorem mixed_cols (n : ℕ) : (code (child mixed n)).columns =
    (code J).columns ++ blocks [high,duo] (bare 3) 3 0 n := by
  have e : (code J).columns = [.nil,high,duo] := by rw [code_J,code_L]; rfl
  have h := cut_root e (bare 3) n
  rw [← mixed_code,show (code J).columns.length = 3 by rw [e]; rfl] at h
  rw [next_code h,TBMSY.Band.list_columns]

theorem mixed_zero : child mixed 0 = J := by
  apply code_inj; apply Scope.cols_inj; rw [mixed_cols,blocks,List.append_nil]

theorem mixed_succ (n : ℕ) : (code (child mixed (n+1))).columns =
    (code (child mixed n)).columns ++ piece n := by
  rw [mixed_cols,mixed_cols,blocks_succ,Nat.zero_add,List.append_assoc]
  simp only [piece,List.map_cons,List.map_nil,duo,bare,raiseColumn,raise]
  rw [band_succ,band_succ]; simp [bump]; rfl

theorem ready_mixed (n : ℕ) : Ready (code (child mixed n)).columns := by
  rw [mixed_cols]
  exact ready_J.more (clear_blocks (by simp [clear_high,clear_duo]) (clear_bare (by decide)) _ _ _)

theorem mixed_length (n : ℕ) : (code (child mixed n)).columns.length = 3+n*3 := by
  induction n with
  | zero => rw [mixed_zero,code_J,code_L]; rfl
  | succ n ih => rw [mixed_succ,List.length_append,ih]; simp [piece]; omega

theorem linked_mixed (n : ℕ) : Link (code (child mixed n)).columns (3+n*3) := by
  induction n with
  | zero => rw [mixed_zero,code_J,code_L]; exact .stop (by decide) rfl
  | succ n ih =>
    rw [mixed_succ]
    have t := mixed_length n
    have k : Link ((code (child mixed n)).columns ++ piece n) (1+(n+1)*3) := by
      apply Link.follow (c := bare (3+n*3)) (q := 3+n*3) (by omega) _
        (by simp [bare,Column.entries]) (List.prefix_refl _) (ih.more _)
      rw [List.getElem?_append_right (by omega),t,show 1+(n+1)*3-1-(3+n*3)=0 by omega]; rfl
    apply Link.follow (c := band (1+(n+1)*3) 2) (by omega) _
      (by rw [band_entries]; intro e m; rw [List.eq_of_mem_replicate m]) _ k
    · rw [List.getElem?_append_right (by omega),t,show 3+(n+1)*3-1-(3+n*3)=2 by omega]; rfl
    · exact ⟨[(1+(n+1)*3,.nil)],rfl⟩

theorem mixed_growth (n : ℕ) : ω ^ R (child mixed n) < R (child mixed (n+1)) := by
  apply payoff (ready_mixed n)
  apply (linked_mixed n).back (c := bare (3+n*3)) (List.prefix_refl _)
  rw [mixed_succ,Expr.columns]
  exact ⟨(piece n).tail,by rw [List.append_assoc]; rfl⟩

theorem mixed_live : Live (code mixed) := ⟨_,_,_,_,mixed_code⟩
theorem mixed_fixed : ω ^ R mixed = R mixed := fixed_of_growth mixed_live mixed_growth
end R5PointAnchor
