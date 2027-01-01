import R5ZFanLetters

/-! 由根返回的原生严格界直接推出帽严格支配较小项的每个实双裸块。 -/
set_option maxHeartbeats 1500000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x y : Cut} {i : ℕ} {d : Forest} {cs : List Column}

theorem head_empty (h : Clean x) : x.val.val.cols.head? = some [] := by
  obtain ⟨_,e,_⟩ := clean_cols h;rw [e];rfl

theorem tail_lt (h : Clean x) (g : Clean y) (l : x.val.val < y.val.val) :
    (Tree.node x.val.val.cols.tail : Forest) < Tree.node y.val.val.cols.tail := by
  have k (E : Forest) : Tree.node E.cols = E := by cases E;rfl
  obtain ⟨_,e,_⟩ := clean_cols h
  obtain ⟨_,f,_⟩ := clean_cols g
  rw [← k x.val.val,← k y.val.val,board_lt,e,f,board,board,List.map_cons,List.map_cons,
    List.cons_lt_cons_iff] at l
  rw [board_lt,e,f];exact (l.resolve_left (lt_irrefl _)).2

theorem root_return (h : Clean x) (u : x.val.val.cols[i]? = some doubleRoot) :
    (Tree.node (x.val.val.cols.drop (i+1)) : Forest) < shift 0 i (.node x.val.val.cols.tail) := by
  have p := (double_at u).pos
  have k := child_at.mp (double_at u)
  have e : x.val.val.colAt (outer i) = some doubleRoot := by
    rw [outer,Tree.colAt,Tree.forestAt];exact u
  have f : parents x.val.val (outer i) = [0,0] := by rw [parents,e];rfl
  have g : IsUpward x.val.val (outer i) 2 0 := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents k,by rw [f];exact le_rfl,by rw [f];simp⟩
  have b : Along x.val.val (outer i) 2 0 := by
    rw [Along,cutStart,if_neg (by decide),f];exact Relation.ReflTransGen.refl
  have z := native_cut x.val.property g (by simp [InLevel]) b (outer_resolve p)
  have o : x.val.val.colAt (outer 0) = some [] := by
    rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← List.head?_eq_getElem?];exact head_empty h
  rw [suffix,suffix,R5Z.Phys.raw,e,R5Z.Phys.raw,o,Option.getD_some,Option.getD_some,
    List.drop_nil,outer_num,Nat.sub_zero,ker_shift_node,List.map_cons,board_lt] at z
  change tokens ([] : Column) :: board (follow x.val.val (outer i)) <
    tokens ([] : Column) :: board ((follow x.val.val (outer 0)).map (Tree.mapCol (shiftVal 0 i))) at z
  rw [ker_shift_node,board_lt]
  rw [← List.drop_one]
  exact ((List.cons_lt_cons_iff.mp z).resolve_left (lt_irrefl _)).2

theorem lift_guard (h : Clean x) (u : x.val.val.cols[i]? = some doubleRoot) (g : Clean y)
    (l : x.val.val < y.val.val) : block x.val.val i < lift y.val.val := by
  have p := (double_at u).pos
  have f := root_return h u
  have t : shiftVal 1 (i-1) ∘ Nat.succ = shiftVal 0 i := by
    funext n;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
  have k := (shift_lt_shift 1 (i-1)).mpr (earlier (tail_lt h g l))
  rw [shift,treeMap_map,t,← shift] at k
  have z := f.trans k
  apply (shift_lt_shift 1 (i-1)).mp
  obtain ⟨m,e⟩ := List.getElem?_eq_some_iff.mp u
  have r := raw_block (x:=x) (i:=i) (cs:=x.val.val.cols.drop (i+1))
    (by rw [List.drop_eq_getElem_cons m,e]) (show Child doubleRoot from ⟨_,_,rfl⟩)
  rw [r,lift,ker_shift_node,List.map_cons,double_shift,board_lt]
  apply List.Lex.cons
  have a : board (segment 1 (x.val.val.cols.drop (i+1))) ≤ board (x.val.val.cols.drop (i+1)) := by
    rw [board,board];exact le_of_not_gt ((List.takeWhile_prefix (l:=x.val.val.cols.drop (i+1)) (stays 1)).map tokens |>.le)
  apply a.trans_lt
  have w (E : Forest) : Tree.node E.cols = E := by cases E;rfl
  rw [← w (capBT _),ker_shift_node,board_lt] at z
  exact z

theorem letters_guard (s : Strong x.val.val) (m : d ∈ letters x.val.val) (g : Clean y)
    (l : x.val.val < y.val.val) : d < lift y.val.val := by
  have c := ((strong_raw _).mp s).1
  have u : d ∈ doubles x.val.val → d < lift y.val.val := by
    intro a
    obtain ⟨w,t⟩ := List.mem_filter.mp a
    obtain ⟨i,k,rfl⟩ := member c w
    exact lift_guard c ((front k).mp t) g l
  rw [letters] at m;split at m
  · rcases prepend_mem m with rfl|m
    · obtain ⟨a,e,k,r,_⟩ := high_spec s
      have j : a.val.val ≤ x.val.val := le_of_not_gt (fun t => r.not_gt ((R5TriProbe.compare _ _).mpr t))
      rw [e];exact lift_strict (head_empty ((strong_raw _).mp k).1) (head_empty g) (j.trans_lt l)
    exact u m
  exact u m
end R5ZFan
