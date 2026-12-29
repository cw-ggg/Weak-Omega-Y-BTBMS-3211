import R5PointAnchorLink
set_option autoImplicit false
namespace R5PointAnchor
open R5WReselectReview TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
open scoped Ordinal
noncomputable section

noncomputable def hook (w : ℕ) (l : 1 < w) : Move := ⟨w,bare 1,.inr ⟨1,l,rfl⟩⟩

noncomputable def Clear (c : Column) : Prop := ∀ j w (l : 1 < w),
    (hook w l).column (raiseColumn 1 j c) = raiseColumn 1 w (raiseColumn 1 j c)

theorem clear_high : Clear high := by
  intro j w l
  simp [hook,high,Move.column,Move.cells,Move.word,raise,raiseColumn,bare,bump]

theorem clear_bare {p : ℕ} (h : 0 < p) : Clear (bare p) := by
  intro j w l
  simp [hook,Move.column,Move.cells,Move.word,raise,raiseColumn,bare,bump,
    show ¬p < 1 by omega,show ¬p+j < 1 by omega]

theorem clear_snoc {p : ℕ} {c : Column} (h : 0 < p) (g : Clear c) (ne : c ≠ .nil) :
    Clear (c.snoc p .nil) := by
  intro j w l
  have e : (hook w l).cells (raiseColumn 1 j c) = raiseColumn 1 w (raiseColumn 1 j c) := by
    rw [← g j w l]; cases c <;> first | contradiction | rfl
  simp only [raiseColumn,Move.column,e,Move.word,raise]
  simp [bump,hook,show ¬p < 1 by omega,show ¬p+j < 1 by omega]

theorem clear_duo : Clear duo := clear_snoc (by decide) (clear_bare (by decide)) (by simp [bare])

theorem Clear.shift {c : Column} (g : Clear c) (k : ℕ) : Clear (raiseColumn 1 k c) := by
  intro j w l
  rw [shift_cols]; exact g _ _ _

noncomputable def Ready (b : List Column) := 1 < b.length ∧ ∃ cs, b = .nil :: cs ∧ ∀ c ∈ cs, Clear c

theorem Ready.more {b : List Column} (g : Ready b) {xs : List Column} (h : ∀ c ∈ xs, Clear c) :
    Ready (b ++ xs) := by
  obtain ⟨l,cs,rfl,f⟩ := g
  exact ⟨by simp only [List.length_append]; omega,cs ++ xs,rfl,fun c m =>
    (List.mem_append.mp m).elim (f c) (h c)⟩

theorem ready_J : Ready (code J).columns := by
  rw [code_J,code_L]
  exact ⟨by decide,[high,duo],rfl,by simp [clear_high,clear_duo]⟩

theorem clear_blocks {cs : List Column} {q : Column} (clear : ∀ c ∈ cs, Clear c) (g : Clear q)
    (w j n : ℕ) : ∀ c ∈ blocks cs q w j n, Clear c := by
  induction n generalizing j with
  | zero => simp [blocks]
  | succ n ih =>
    intro c h
    rw [blocks,List.mem_cons,List.mem_append] at h
    rcases h with rfl|m|m
    · exact g.shift _
    · obtain ⟨a,k,rfl⟩ := List.mem_map.mp m; exact (clear a k).shift _
    · exact ih _ _ m

variable {x y z : Cut}

theorem double_cols (e : code y = (code x).snoc duo) {cs : List Column}
    (h : (code x).columns = .nil :: cs) (n : ℕ) :
    (code (child y n)).columns = (code x).columns ++ blocks cs (bare 1) (code x).columns.length 0 n := by
  have t := cut_root h (bare 1) n
  rw [show (code x).snoc ((bare 1).snoc 1 .nil) = code y from e.symm] at t
  rw [next_code t, TBMSY.Band.list_columns]

theorem double_zero (e : code y = (code x).snoc duo) (g : Ready (code x).columns) : child y 0 = x := by
  obtain ⟨_,_,h,_⟩ := g
  apply code_inj; apply Scope.cols_inj; rw [double_cols e h,blocks,List.append_nil]

theorem double_step (e : code y = (code x).snoc duo) (g : Ready (code x).columns) (n : ℕ) :
    R (child y (n+1)) = R x * ω ^ R (child y n) := by
  obtain ⟨l,cs,h,f⟩ := g
  apply rank_power (u := hook _ l) h rfl rfl
  apply Scope.cols_inj
  rw [join,Expr.columns_append,Move.cols,double_cols e h,recursion h,double_cols e h]
  generalize hd : (code x).columns.length = w at *
  rw [h]
  simp only [List.cons_append,List.tail_cons,List.map_cons]
  have t : ∀ c ∈ cs ++ blocks cs (bare 1) w 0 n, Clear c := fun c m =>
    (List.mem_append.mp m).elim (f c) (clear_blocks f (clear_bare (by decide)) _ _ _ c)
  have eq : (cs ++ blocks cs (bare 1) w 0 n).map (hook w l).column =
      (cs ++ blocks cs (bare 1) w 0 n).map (raiseColumn 1 w) :=
    List.map_congr_left fun c m => by simpa only [fixedCol] using (t c m) 0 w l
  rw [eq]; rfl

theorem double_rank (e : code y = (code x).snoc duo) (g : Ready (code x).columns)
    (fix : ω ^ R x = R x) : R y = OneY.PairPTO.epsilonAbove (R x) := by
  rw [rank_limit (x := y) ⟨_,_,_,_,e⟩]
  exact R5TriAnchor.jump_limit fix (fun n => R (child y n)) (by rw [double_zero e g]) (double_step e g)

theorem payoff (g : Ready (code x).columns)
    (p : R4Prefix.Path ((code x).snoc duo) (code y)) : ω ^ R x < R y := by
  obtain ⟨z,e,l⟩ := of_path p
  have lt := (smaller (x := z) (by simp [e]) 1).trans_le l
  rw [double_step e g 0,double_zero e g] at lt
  obtain ⟨_,_,h,_⟩ := g
  exact (Ordinal.le_mul_right _ (lt_of_le_of_lt bot_le (smaller (first_nil h) 0))).trans_lt lt

theorem fixed_of_growth (h : Live (code x))
    (g : ∀ n, ω ^ R (child x n) < R (child x (n+1))) : ω ^ R x = R x := by
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  conv => lhs; rw [rank_limit h,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun n => ((g n).trans (smaller h.ne _)).le
end
end R5PointAnchor
