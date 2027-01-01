import R5ZPasteReal

/-! 严格支撑保证有真正的原生上界。在全高起点用三裸的展开逼近。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open R5PointAnchor (code duo child)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT R5Z.Phys
open R4Validity (enc col)
variable {x y a b : Cut} {d t F G : Forest} {cs ds es : List Column} {i : ℕ}

theorem node_cols (F : Forest) : Tree.node F.cols = F := by cases F;rfl

theorem prefix_le (p : F.cols <+: G.cols) : F ≤ G := by
  rw [← node_cols F,← node_cols G,board_le]
  exact le_of_not_gt (p.map tokens).le

theorem app_le (cs : List Column) : Tree.node (cs ++ ds) ≤ (Tree.node (cs ++ es) : Forest) ↔
    Tree.node ds ≤ (Tree.node es : Forest) := by
  rw [board_le,board_le]
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [← not_lt,← not_lt (a:=board es)]
    change ¬ (tokens a :: board (cs ++ es)) < (tokens a :: board (cs ++ ds)) ↔ _
    rw [List.cons_lt_cons_iff,or_iff_right (lt_irrefl _),and_iff_right rfl,not_lt,not_lt];exact ih

theorem adjoin_le (F : Forest) : adjoin F d ≤ adjoin F t ↔ d ≤ t := by
  rw [adjoin,adjoin,app_le,node_cols,node_cols,← not_lt,← not_lt (a:=t),shift_lt_shift]

theorem adjoin_lt (F : Forest) : adjoin F d < adjoin F t ↔ d < t := by
  rw [← not_le,adjoin_le,not_le]

def grow (F : Forest) (cs : List Column) : List Column :=
  F.cols.tail ++ doubleRoot :: cs.map (Tree.mapCol (shiftVal 0 F.cols.length))

theorem growing (F : Forest) (h : (Tree.node cs : Forest) ≤ Tree.node ds) :
    (Tree.node (grow F cs) : Forest) ≤ Tree.node (grow F ds) := by
  rw [grow,grow,app_le]
  apply (app_le (ds:=cs.map (Tree.mapCol (shiftVal 0 F.cols.length))) (es:=ds.map (Tree.mapCol (shiftVal 0 F.cols.length))) [doubleRoot]).mpr
  rw [← ker_shift_node,← ker_shift_node]
  exact shift_le_shift_D3 _ _ h

theorem growth_bound (h : (Tree.node cs : Forest) ≤ Tree.node (grow F cs)) (p : F.cols.tail <+: cs)
    (n : ℕ) (l : cs.length ≤ n) :
    (Tree.node cs : Forest) ≤ Tree.node ((grow F)^[n] F.cols.tail) := by
  have v (m : ℕ) : (Tree.node cs : Forest) ≤ Tree.node ((grow F)^[m] cs) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply'];exact h.trans (growing _ ih)
  have w : ((grow F)^[n] F.cols.tail <+: (grow F)^[n] cs) ∧ n ≤ ((grow F)^[n] F.cols.tail).length := by
    clear l
    induction n with
    | zero => exact ⟨p,Nat.zero_le _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',grow,grow]
      obtain ⟨⟨u,t⟩,r⟩ := ih
      rw [← t,List.map_append]
      exact ⟨⟨u.map (Tree.mapCol (shiftVal 0 F.cols.length)),by simp⟩,by simp only [List.length_append,List.length_cons,List.length_map];omega⟩
  obtain ⟨⟨u,t⟩,r⟩ := w
  have e := v n
  rw [← t] at e
  by_contra! k
  rw [board_lt] at k
  rw [board_le] at e
  rcases e.eq_or_lt with g|g
  · have len := congrArg List.length g
    simp only [board,List.length_map,List.length_append] at len
    obtain rfl := List.length_eq_zero_iff.mp (show u.length = 0 by omega)
    rw [List.append_nil] at g;exact k.ne g.symm
  obtain ⟨ds,b,_⟩ := board_interval k.le g
  have len := congrArg List.length b
  rw [List.length_append] at len
  obtain rfl := List.length_eq_zero_iff.mp (show ds.length = 0 by omega)
  rw [List.append_nil] at b;rw [b] at k;exact lt_irrefl _ k

theorem grow_needed (s : Strong x.val.val) (p : DoubleBlock d) (k : primary d ≤ adjoin x.val.val d) :
    (Tree.node (adjoin x.val.val d).cols.tail : Forest) ≤
      Tree.node (grow x.val.val (adjoin x.val.val d).cols.tail) := by
  obtain ⟨u,g,_⟩ := clean_cols ((strong_raw _).mp s).1
  have l : 1 ≤ x.val.val.cols.length := by rw [g];simp
  rw [primary,material_le (by rw [adjoin,Tree.cols,g];rfl)] at k
  have b := shift_le_shift_D3 1 (x.val.val.cols.length-1) k
  have z (f : Forest) : shift 1 (x.val.val.cols.length-1) (shift 0 1 f) = shift 0 x.val.val.cols.length f := by
    have t : shiftVal 1 (x.val.val.cols.length-1) ∘ shiftVal 0 1 = shiftVal 0 x.val.val.cols.length := by
      funext n;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
    rw [shift,shift,shift,treeMap_map,t]
  rw [z,ker_shift_node,ker_shift_node] at b
  have r : (shift 1 (x.val.val.cols.length-1) d).cols =
      doubleRoot :: d.cols.tail.map (Tree.mapCol (shiftVal 1 (x.val.val.cols.length-1))) := by
    obtain ⟨ds,e⟩ := p.start
    conv_lhs => rw [← node_cols d]
    rw [e,ker_shift_node,List.map_cons,double_shift];rfl
  have t : (adjoin x.val.val d).cols.tail = x.val.val.cols.tail ++ (shift 1 (x.val.val.cols.length-1) d).cols := by
    rw [adjoin,Tree.cols,List.tail_append_of_ne_nil (by rw [g];simp)]
  rw [grow]
  conv_lhs => rw [t,r]
  rw [app_le]
  exact (app_le [doubleRoot]).mpr b

theorem grows (s : Strong x.val.val) (v : code y = (code x).snoc trio) (n : ℕ) :
    (child y n).val.val.cols = [] :: ((grow x.val.val)^[n] x.val.val.cols.tail) := by
  obtain ⟨cs,k,_⟩ := clean_cols ((strong_raw _).mp s).1
  have g : (code x).columns = .nil :: cs.map col := by rw [code,R4Validity.columns,k];rfl
  have u (m : ℕ) : (code (child y m)).columns = (code x).columns ++
      R5PointAnchor.blocks (cs.map col) duo (code x).columns.length 0 m := by
    have t := R5PointAnchor.cut_root g duo m
    rw [← show code y = (code x).snoc (duo.snoc 1 .nil) from v] at t
    rw [R5PointAnchor.next_code t,TBMSY.Band.list_columns]
  have inj (F : Forest) (l : List Column) (h : (enc F).columns = l.map col) : F.cols = l := by
    have b : F = Tree.node l := R4Validity.enc_injective (TBMSY.BTBMS.NER.Raw.Scope.cols_inj
      (h.trans (R4Validity.columns (.node l)).symm))
    rw [b];rfl
  induction n with
  | zero =>
    apply inj;rw [← code,u,R5PointAnchor.blocks,List.append_nil,code,R4Validity.columns,k];rfl
  | succ n ih =>
    apply inj;rw [← code,u,R5PointAnchor.recursion g,← u,Function.iterate_succ_apply',grow]
    have u' := R4Validity.raise_enc 0 (code x).columns.length (Tree.node (child y n).val.val.cols.tail)
    have f := congrArg TBMS.Native.Expr.columns u'
    rw [TBMSY.BTBMS.NER.Raw.raised_columns,ker_shift_node,R4Validity.columns,R4Validity.columns,
      Tree.cols,Tree.cols,List.map_tail,← R4Validity.columns] at f
    rw [code,zero_add] at f
    rw [code,code,f,ih,List.tail_cons,R4Validity.columns,List.length_map,k]
    simp only [List.tail_cons,List.map_cons,List.map_append,col_double,List.cons_append]

theorem high_cover (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) (p : DoubleBlock d)
    (b : primary d ≤ adjoin x.val.val d) : ∃ y, code y = (code x).snoc trio ∧ adjoin x.val.val d ≤ (child y (adjoin x.val.val d).cols.tail.length).val.val := by
  obtain ⟨y,h⟩ := ordinary (tall s u)
  refine ⟨y,h,?_⟩
  obtain ⟨cs,e,_⟩ := clean_cols ((strong_raw _).mp s).1
  have g : x.val.val.cols.tail <+: (adjoin x.val.val d).cols.tail := by
    rw [adjoin,Tree.cols,List.tail_append_of_ne_nil (by rw [e];simp)]
    exact List.prefix_append _ _
  have w := growth_bound (grow_needed s p b) g _ le_rfl
  have t := (app_le [[]]).mpr w
  rw [List.singleton_append,List.singleton_append,← grows s h,node_cols] at t
  have q : [] :: (adjoin x.val.val d).cols.tail = (adjoin x.val.val d).cols := by
    rw [adjoin,Tree.cols,e,List.cons_append,List.tail_cons]
  rwa [q,node_cols] at t
end R5ZPaste
