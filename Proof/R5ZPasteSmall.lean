import R5ZPasteChain

/-! 第一枚非平凡双裸块的任意起点拼接。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT
open R5PointAnchor (code child duo bare)
open R4Validity (enc col)
variable {x y : Cut} {d : Forest} {ws : List Forest}

def small : Forest := .node [doubleRoot,[(1,.empty)]]

theorem small_block : DoubleBlock small := by decide

theorem small_bottom : lift rootBT < small := by decide

theorem small_of_more (s : Strong x.val.val) (p : DoubleBlock d) (h : Admission x y d)
    (n : d ≠ lift rootBT) : Native (adjoin x.val.val small) := by
  obtain ⟨z,v',_⟩ := R5ZFan.successor s
  have v : adjoin x.val.val (lift rootBT) = z.val.val := v'
  have e := last_block p h
  have g := last_block (show DoubleBlock (lift rootBT) by decide) (install s (by decide : DoubleBlock (lift rootBT)) v).1
  have q : ∃ c cs, (code y).columns = (code z).columns ++ c :: cs := by
    obtain ⟨cs,t⟩ := (p.shifted (x.val.val.cols.length-1)).start
    cases cs with
    | nil =>
      have a : d.cols.length = 1 := by rw [← width_shift _ (x.val.val.cols.length-1),t];rfl
      obtain ⟨cs,b⟩ := p.start
      rw [b,List.length_cons] at a
      rw [List.length_eq_zero_iff.mp (by omega : cs.length = 0)] at b
      exact (n ((node_cols d).symm.trans (congrArg Tree.node b))).elim
    | cons a cs =>
      refine ⟨col a,cs.map col,?_⟩
      rw [code,code,R4Validity.columns,R4Validity.columns,h.2.2,← v',double,adjoin,Tree.cols,Tree.cols,t,
        List.map_append,List.map_append,List.append_assoc];rfl
  obtain ⟨c,cs,k⟩ := q
  have j : (code z).columns.length = x.val.val.cols.length + 1 := by
    simp [code,R4Validity.columns,← v',double,Tree.cols]
  have l := e.2 c (by rw [k,← j,List.drop_left];exact .head _)
  have u : ((code z).snoc c).columns <+: (code y).columns := ⟨cs,by rw [k,TBMS.Native.Expr.columns,List.append_assoc];rfl⟩
  have w := R4Prefix.columns (R5PointAnchor.gen y) u
  obtain ⟨a,b,_⟩ := R5PointAnchor.of_path
    ((Period.turn g (R4Prefix.generated (R5PointAnchor.gen y) w) l).trans w)
  refine ⟨a,R4Validity.enc_injective ?_⟩
  change _ = code a
  rw [b,code,← v']
  have i : 0 < x.val.val.cols.length := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)
  have eq : adjoin x.val.val small = Tree.node ((double x.val.val).cols ++ [[(x.val.val.cols.length,.empty)]]) := by
    simp [adjoin,small,shift,Tree.map,Tree.mapCols,Tree.mapCol,doubleRoot,lowRoot,double,Tree.cols,Tree.empty,
      shiftVal]
    change 1+(x.val.val.cols.length-1) = x.val.val.cols.length;omega
  rw [eq,R4Validity.enc_snoc,node_cols]
  simp [col,R4Validity.cell,R4Validity.enc_empty,bare];rfl

theorem small_at_root (s : Strong x.val.val) (e : x.val.val = rootBT) : Native (adjoin x.val.val small) := by
  obtain ⟨a,h⟩ := ordinary (tall s (by rw [e];decide))
  let d : Forest := .node [doubleRoot,[(1,.empty),(1,.empty)]]
  have t : adjoin x.val.val d = (child a 2).val.val := by
    rw [← node_cols (child a 2).val.val,grows s h,e];rfl
  exact small_of_more s (by unfold d;decide : DoubleBlock d) (install s (by unfold d;decide : DoubleBlock d) t).1
    (by unfold d;decide)

theorem root_lt (s : Strong x.val.val) (u : x.val.val ≠ rootBT) : rootBT < x.val.val := by
  apply lt_of_le_of_ne _ u.symm
  obtain ⟨cs,e,_⟩ := clean_cols ((strong_raw _).mp s).1
  exact prefix_le ⟨cs,e.symm⟩

theorem last_form (n : ws ≠ []) : ∃ u e, ws = u ++ [e] := by
  induction ws using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a b => exact ⟨a,b,rfl⟩

theorem small_paste : Pasting small := by
  intro x s l _
  by_cases r : x.val.val = rootBT
  · exact small_at_root s r
  obtain ⟨ws,d,e⟩ := last_form (letters_nonempty (x:=x) ⟨s,r⟩)
  obtain ⟨a,b,v,h⟩ := last_again (show Image (ws ++ [d]) from ⟨x,⟨s,r⟩,by
    rw [scan_letters ((strong_raw _).mp s).1,e]⟩)
  obtain rfl := letters_inj s h.1 (e.trans v.symm)
  have m : d ∈ letters x.val.val := by rw [e];simp
  refine small_of_more s (letters_block s m) h ?_
  intro k
  have z : d ∈ doubles x.val.val → False := fun t => small_bottom.not_ge (k ▸ l _ t)
  rw [letters] at m;split at m
  · next q =>
    rcases prepend_mem m with f|f
    · obtain ⟨c,t,u,_⟩ := high_spec s
      have ne := (high_trivial s).mpr q
      rw [t] at ne
      have w := lift_strict (x:=rootBT) rfl (head_empty ((strong_raw _).mp u).1) (root_lt u ne)
      rw [t,k] at f;exact w.ne f
    exact z f
  exact z m

theorem small_data : best small = Tree.node [[],lowRoot] ∧ support small = rootBT ∧ strictSupport small = [] := by
  decide

theorem small_native : Native (best small) := by
  obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
  have s := (strong_raw _).mpr ((strong a).mpr (.inl e))
  obtain ⟨z,w,_⟩ := R5ZFan.successor s
  have r : a.val.val = rootBT := unit.mpr e
  rw [r] at w
  have g := R5PointAnchor.gen z
  rw [code,← w,enc_double] at g
  have p := R4Prefix.head_bare (p:=1) (x:=.nil) (c:=.nil) g ⟨[(1,.nil)],rfl⟩
  obtain ⟨x,k,_⟩ := R5PointAnchor.of_path (x:=z) (b:=(enc rootBT).snoc (bare 1)) (by rw [code,← w,enc_double];exact p)
  exact ⟨x,small_data.1.trans (R4Validity.enc_injective (by rw [← code,k,← (col_low lowRoot).mpr rfl];exact R4Validity.enc_snoc [[]] lowRoot))⟩
end R5ZPaste
