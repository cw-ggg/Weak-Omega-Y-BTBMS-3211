import R5PointAnchorMixed
/-! 普通 L 的 ε 性，不依赖跨系统种子比较。 -/
set_option autoImplicit false
namespace R5PointAnchor
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Ordinal
open R5TriProbe (R)
open scoped Ordinal

noncomputable def stars (n : ℕ) := TBMS.Floor.refine .nil 1 (List.replicate n (LetterHeight.pile 1 1))

theorem stars_entries (n : ℕ) : (stars n).entries = List.replicate n (1,LetterHeight.pile 1 1) := by
  simp [stars,TBMS.Floor.refine_entries,Column.entries]

theorem stars_succ (n : ℕ) : stars (n+1) = (stars n).snoc 1 (LetterHeight.pile 1 1) := by
  apply column_eq; rw [stars_entries,Column.entries,stars_entries,List.replicate_succ']

theorem stars_seed (n : ℕ) : code (R5TriProbe.child 1 n) = one.snoc (stars (n+1)) :=
  R5TriProbe.code_A _ _

theorem stars_clear (n : ℕ) : Clear (stars (n+1)) := by
  intro j w l
  induction n with
  | zero =>
    change (hook w l).column (raiseColumn 1 j (.snoc .nil 1 (.snoc .nil ((bare 2).snoc 2 .nil)))) =
      raiseColumn 1 w (raiseColumn 1 j (.snoc .nil 1 (.snoc .nil ((bare 2).snoc 2 .nil))))
    simp [hook,Move.column,Move.cells,Move.word,raise,raiseColumn,bare,bump]
  | succ n ih =>
    rw [stars_succ]
    have e : (hook w l).cells (raiseColumn 1 j (stars (n+1))) = raiseColumn 1 w (raiseColumn 1 j (stars (n+1))) := by
      rw [← ih,stars_succ]; rfl
    change (hook w l).column (raiseColumn 1 j ((stars _).snoc 1 (.snoc .nil ((bare 2).snoc 2 .nil)))) = _
    rw [raiseColumn,Move.column,e]
    simp [hook,Move.word,Move.column,Move.cells,raise,raiseColumn,bare,bump,LetterHeight.pile_succ]
    constructor
    · rfl
    · simp [KCheck.UnderK.Second.two,KCheck.UnderK.Second.bare,raiseColumn,raise,bump]

theorem copy_two (c : Column) : Raw.fs (one.snoc (c.snoc 1 .nil)) 2 =
    some ((one.snoc c).snoc (raiseColumn 1 1 c)) := by
  change splice 0 (one.snoc (c.snoc 1 .nil)) ⟨1,2,c,0,false⟩ 2 = _
  have e : retain 1 1 [] c.entries = [] := by rw [retain]
  unfold splice
  rw [if_neg (by simp [TBMS.Native.one,Expr.columns]), if_neg (by simp [TBMS.Native.one,Expr.columns,Expr.ofColumns])]
  change some (replace 0 0 (loop ⟨1,2,c,0,false⟩ (.snoc .nil (c.snoc 1 .nil))
      (retain 1 1 [] c.entries) 0 2) 0 (one.snoc (c.snoc 1 .nil))) = _
  rw [e]
  simp [loop,prepend,replace,← raised_entries,fixedCol,listed,fixed0,raise,Expr.columns,TBMSY.Band.list_columns]
  rfl

theorem stars_bare (n : ℕ) : R4Prefix.Path ((one.snoc (stars (n+1))).snoc (bare 2))
    (code (R5TriProbe.child 1 (n+1))) := by
  let c := stars (n+1)
  let mid := one.snoc (c.snoc 1 .nil)
  have h : R4Prefix.Path mid (code (R5TriProbe.child 1 (n+1))) := by
    rw [stars_seed,stars_succ]
    exact Raw.walk_path (KCheck.UnderK.Second.Trim.Cut.inside one c 1 (LetterHeight.cut_pile 1 1)).walk
  have t := h.head (show Raw.Step ((one.snoc c).snoc (raiseColumn 1 1 c)) mid from
    ⟨by simp [mid],2,copy_two c⟩)
  apply Relation.ReflTransGen.trans _ t
  apply R4Prefix.head_bare (p := 2) (x := raise 1 1 (LetterHeight.pile 1 1))
    (R4Prefix.generated (gen _) t)
  simp only [c,raised_entries,stars_entries,List.replicate_succ,List.map_cons]
  exact ⟨_,rfl⟩

theorem bare_slot (c : Column) : Raw.fs ((one.snoc c).snoc (bare 2)) 1 =
    some ((one.snoc c).snoc (.ofEntries (c.entries.map fun v => (v.1,raise 2 1 v.2)))) := by
  change splice 0 ((one.snoc c).snoc (bare 2)) ⟨2,3,.nil,0,false⟩ 1 = _
  have t : retain 2 1 c.entries [] = c.entries := by cases c.entries <;> rw [retain]
  unfold splice
  rw [if_neg (by simp [TBMS.Native.one,Expr.columns]),
    if_neg (by simp [TBMS.Native.one,Expr.columns,Expr.ofColumns])]
  change some (replace 0 0 (loop ⟨2,3,.nil,0,false⟩ (.snoc .nil (bare 2))
    (retain 2 1 c.entries []) 0 1) 0 ((one.snoc c).snoc (bare 2))) = _
  rw [t,replace,fixed0]; rfl

theorem stars_duo (n : ℕ) : R4Prefix.Path ((one.snoc (stars (n+1))).snoc duo)
    (code (R5TriProbe.child 1 (n+1))) := by
  let c := stars (n+1)
  let a := (one.snoc c).snoc (.snoc .nil 1 (.snoc .nil ((bare 3).snoc 3 .nil)))
  let z := (one.snoc c).snoc (.snoc .nil 1 (.snoc .nil (bare 3)))
  let m := Column.ofEntries (c.entries.map fun v => (v.1,raise 2 1 v.2))
  have t := (stars_bare n).head (show Raw.Step ((one.snoc c).snoc m) ((one.snoc c).snoc (bare 2))
    from ⟨by simp,1,bare_slot c⟩)
  have h : R4Prefix.Path a ((one.snoc c).snoc m) := by
    apply R4Prefix.heads (R4Prefix.generated (gen _) t) (by simp)
    simp only [m,c,TBMS.Geometry.entries_of_list,stars_entries,List.replicate_succ,List.map_cons]
    exact ⟨_,rfl⟩
  have w : R4Prefix.Path z a := by
    apply R4Prefix.Archive.atom (R4Prefix.generated (gen _) (h.trans t))
    exact .inside (.heads (by simp [bare]) ⟨[(3,.nil)],rfl⟩)
  have sp : Raw.fs z 1 = some ((one.snoc c).snoc duo) := by
    exact LetterHeight.special (one.snoc c) .nil 0 .nil 2 (by decide)
  exact (w.trans (h.trans t)).head ⟨by simp [z],1,sp⟩

theorem seed_growth (n : ℕ) : ω ^ R (R5TriProbe.child 1 n) < R (R5TriProbe.child 1 (n+1)) := by
  apply payoff
  · rw [stars_seed]
    exact ⟨by simp [TBMS.Native.one,Expr.columns],[stars (n+1)],rfl,by simpa using stars_clear n⟩
  · rw [stars_seed]; exact stars_duo n

theorem seed_fixed : ω ^ R L = R L := by
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  rw [show R L = _ from (R5TriProbe.limit_A 1).symm,
    (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (seed_growth n).le.trans (Ordinal.le_iSup _ (n+1))

theorem J_rank : R J = OneY.PairPTO.epsilonAbove (R L) := jump_rank seed_fixed
end R5PointAnchor
