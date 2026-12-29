import R5PointAnchorDouble
/-! T 的全部子项再切一次。各个新列的所有行、直接父和秩增长。 -/
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
open scoped Ordinal

noncomputable def band (p k : ℕ) : Column := Column.ofEntries (List.replicate k (p,.nil))

theorem band_succ (p k : ℕ) : band p (k+1) = (band p k).snoc p .nil := by
  rw [band,band,List.replicate_succ',Column.ofEntries,List.foldl_append]; rfl

theorem band_entries (p k : ℕ) : (band p k).entries = List.replicate k (p,.nil) :=
  TBMS.Geometry.entries_of_list _

theorem row_code (k : ℕ) : code (row k) = (code J).snoc ((band 3 k).snoc 3 .nil) := by
  rw [code,row_val,code_J,code_L,← band_succ]
  simp only [R5TriAnchor.ladder,R5TriAnchor.r,R5TriAnchor.l,R5TriAnchor.bare,
    R4Validity.enc_node,R4Validity.enc_empty,R4Validity.col,R4Validity.cell,
    List.map_cons,List.map_nil,List.map_replicate]
  rfl

noncomputable def seam (k j : ℕ) : Column := Column.ofEntries
  (List.replicate k (3+j,.nil) ++ List.replicate (2-k) (1,.nil))

noncomputable def query (k : ℕ) : Focus := ⟨3,4,band 3 k,0,false⟩

theorem row_retain (k : ℕ) : retain 3 1 duo.entries (band 3 k).entries =
    List.replicate (2-k) (1,.nil) := by
  rw [band_entries]
  match k with
  | 0 => simp [duo,bare,Column.entries,retain]
  | 1 => simp [duo,bare,Column.entries,retain,raise]; rfl
  | k+2 =>
    simp only [duo,bare,Column.entries,List.nil_append,List.cons_append,
      List.replicate_succ,retain,raise,(cmp_eq_iff _ _).mpr rfl]
    rw [show 2-(k+2) = 0 by omega]; rfl

theorem row_loop (k j n : ℕ) :
    loop (query k) (.snoc .nil ((band 3 k).snoc 3 .nil)) (List.replicate (2-k) (1,.nil)) j n =
      (List.range' j n).map (seam k) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,List.range'_succ,List.map_cons]
    simp [prepend,query,band_entries,raised,bump,raise,replace,Expr.columns,seam,TBMSY.Band.list_columns]

theorem row_cols (k n : ℕ) : (code (child (row k) n)).columns =
    (code J).columns ++ (List.range n).map (seam k) := by
  have eq : Raw.fs (code (row k)) n =
      some (.ofColumns ((code J).columns ++ (List.range n).map (seam k))) := by
    rw [row_code,Raw.fs,run,locate,code_J,code_L]
    let c := ((band 3 k).snoc 3 .nil)
    let b := (one.snoc high).snoc duo
    change splice 0 (b.snoc c) (query k) n = some (.ofColumns (b.columns ++ _))
    unfold splice
    have t : (b.snoc c).columns.drop 3 = [c] := rfl
    have r : ((b.snoc c).columns[2]?).getD .nil = duo := rfl
    simp only [query,show ¬(3 ≤ 0 ∨ 0+(b.snoc c).columns.length < 3 ∨ 4 ≤ 3) by change ¬(3 ≤ 0 ∨ 0+4 < 3 ∨ 4 ≤ 3); decide,
      ite_false,Nat.sub_zero,show 3-1 = 2 by rfl,r,t,show 4-3 = 1 by rfl,row_retain]
    rw [if_neg (by simp [Expr.ofColumns]),replace,fixed0,List.range_eq_range']
    exact congrArg (fun z => some (Expr.ofColumns (b.columns ++ z))) (row_loop k 0 n)
  rw [next_code eq,TBMSY.Band.list_columns]

theorem row_zero (k : ℕ) : child (row k) 0 = J := by
  apply code_inj; apply Scope.cols_inj; rw [row_cols]; simp

theorem row_succ (k n : ℕ) : code (child (row k) (n+1)) = (code (child (row k) n)).snoc (seam k n) := by
  apply Scope.cols_inj; rw [Expr.columns,row_cols,row_cols,List.range_succ]; simp

theorem clear_band (p k : ℕ) (h : 0 < p) : Clear (band p (k+1)) := by
  induction k with
  | zero => exact clear_bare h
  | succ k ih =>
    rw [band_succ]; exact clear_snoc h ih (by rw [band_succ]; simp)

theorem clear_seam (k n : ℕ) : Clear (seam k n) := by
  match k with
  | 0 => exact clear_duo
  | 1 => exact clear_snoc (by decide : 0 < 1) (clear_bare (show 0 < 3+n by omega)) (by simp)
  | k+2 =>
    have e : seam (k+2) n = band (3+n) (k+2) := by
      rw [seam,show 2-(k+2) = 0 by omega,List.replicate_zero,List.append_nil]; rfl
    rw [e]; exact clear_band _ _ (by omega)

theorem ready_row (k n : ℕ) : Ready (code (child (row k) n)).columns := by
  rw [row_cols]; apply ready_J.more
  intro c m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact clear_seam _ _

theorem seam_first (k n : ℕ) : (bare (3+n)).entries <+: (seam (k+1) n).entries := by
  rw [seam,TBMS.Geometry.entries_of_list,List.replicate_succ,List.cons_append]
  exact ⟨List.replicate k (3+n,.nil) ++ List.replicate (2-(k+1)) (1,.nil),rfl⟩

theorem seam_flat (k n : ℕ) : ∀ e ∈ (seam k n).entries, e.2 = Expr.nil := by
  rw [seam,TBMS.Geometry.entries_of_list]
  intro e h
  rcases List.mem_append.mp h with a|a <;> rw [List.eq_of_mem_replicate a]

theorem linked_row (k n : ℕ) : Link (code (child (row (k+1)) n)).columns (3+n) := by
  induction n with
  | zero => rw [row_zero,code_J,code_L]; exact .stop (by decide) rfl
  | succ n ih =>
    rw [row_succ,Expr.columns]
    apply Link.follow (by omega) _ (seam_flat (k+1) n) (seam_first k n) (ih.more _)
    have length : (code (child (row (k+1)) n)).columns.length = 3+n := by
      rw [row_cols,List.length_append,List.length_map,List.length_range,code_J,code_L]; rfl
    rw [List.getElem?_append_right (by omega),length,show 3+(n+1)-1-(3+n) = 0 by omega]; rfl

theorem row_growth (k n : ℕ) : ω ^ R (child (row k) n) < R (child (row k) (n+1)) := by
  apply payoff (ready_row k n)
  cases k with
  | zero => rw [row_succ]; exact .refl
  | succ k =>
    apply (linked_row k n).back (seam_first k n)
    rw [row_succ]

theorem row_live (k : ℕ) : Live (code (row k)) := ⟨_,_,_,_,row_code k⟩

theorem row_rank (k : ℕ) : R (row k) = ⨆ n, R (child (row k) n) := rank_limit (row_live k)

theorem row_fixed (k : ℕ) : ω ^ R (row k) = R (row k) :=
  fixed_of_growth (row_live k) (row_growth k)

theorem T_live : Live (code T) := by
  change Live (R4Validity.enc R5TriAnchor.peak)
  simp only [R5TriAnchor.peak,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    List.map_cons,List.map_nil]
  exact ⟨_,_,_,_,rfl⟩

theorem T_rank : R T = ⨆ n, R (row n) := rank_limit T_live

theorem T_fixed : ω ^ R T = R T := by
  rw [T_rank,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact congrArg iSup (funext row_fixed)

theorem jump_fixed : ω ^ R J = R J := by
  have live : Live (code J) := ⟨_,_,_,_,code_J⟩
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  conv => lhs; rw [rank_limit live,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have h : R (term (n+1)) < R J := smaller live.ne _
  rw [term_rank] at h
  have pos : 0 < R L := lt_of_le_of_lt bot_le (smaller (x := L) (by rw [code_L]; simp) 0)
  exact ((Ordinal.le_mul_right _ pos).trans_lt h).le

theorem row0_steps (n : ℕ) : R (child (row 0) n) = (OneY.PairPTO.epsilonAbove^[n]) (R J) := by
  induction n with
  | zero => rw [row_zero]; rfl
  | succ n ih =>
    have fix : ω ^ R (child (row 0) n) = R (child (row 0) n) := by
      rw [ih]
      cases n with
      | zero => exact jump_fixed
      | succ => rw [Function.iterate_succ_apply']; exact OneY.PairPTO.epsilonAbove_fixed _
    rw [double_rank (row_succ 0 n) (ready_row 0 n) fix,ih,Function.iterate_succ_apply']

theorem row0_rank : R (row 0) = ⨆ n : ℕ, (OneY.PairPTO.epsilonAbove^[n]) (R J) := by
  rw [row_rank]; exact congrArg iSup (funext row0_steps)
end R5PointAnchor
