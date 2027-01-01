import R5ZSupportBTScope

/-! 由两份材料界直接确定首字母支撑，不先假定最大材料标准。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
variable {x y : Cut} {F G d : Forest} {i : ℕ} {bs cs ds : List Column} {c : Column}

theorem board_interval (k : board bs ≤ board cs) (l : board cs < board (bs ++ ds)) :
    ∃ t, cs = bs ++ t ∧ board t < board ds := by
  induction bs generalizing cs with
  | nil => exact ⟨cs,rfl,l⟩
  | cons a bs ih =>
    cases cs with
    | nil => exact ((List.nil_lt_cons _ _).not_ge k).elim
    | cons b cs =>
      have v := cons_cases (show tokens a :: board bs ≤ tokens b :: board cs from k)
      have w := List.cons_lt_cons_iff.mp
        (show tokens b :: board cs < tokens a :: board (bs ++ ds) from l)
      have z := v.elim le_of_lt (fun h => h.1.le)
      obtain ⟨e,u⟩ := w.resolve_left z.not_gt
      obtain ⟨_,rfl,t⟩ := ih (v.resolve_left e.not_gt).2 u
      obtain rfl := tokens_inj e;exact ⟨_,rfl,t⟩

theorem scan_before (h : ChildAt F i) (e : G.cols = F.cols ++ c :: cs) (u : stays 1 c = false) :
    scanAt G i = scanAt F i := by
  obtain ⟨a,g,_⟩ := h
  obtain ⟨l,t⟩ := List.getElem?_eq_some_iff.mp g
  have r (ds : List Column) : segment 1 (ds ++ c :: cs) = segment 1 ds := by
    induction ds with
    | nil => simp [segment,u]
    | cons a ds ih =>
      rw [segment,segment,List.cons_append,List.takeWhile_cons,List.takeWhile_cons]
      split <;> simp [segment] at *;assumption
  rw [scanAt,scanAt,trim,trim,tailAt,tailAt,Tree.cols,Tree.cols,e,List.drop_append_of_le_length l.le,
    List.drop_eq_getElem_cons l,t,List.cons_append,List.tail_cons,List.tail_cons,r];rfl

theorem scan_append (h : Clean x) (e : G.cols = x.val.val.cols ++ c :: cs) (u : stays 1 c = false) :
    scanBlocks G = blocks x.val.val ++ scanAt G x.val.val.cols.length ::
      (sites (x.val.val.cols.length+1) cs).map (scanAt G) := by
  have p := width_pos (R5Global.Ordinary.positive h)
  rw [scanBlocks,e,List.tail_append_of_ne_nil (List.length_pos_iff.mp p),sites_append,
    List.length_tail,Nat.add_sub_of_le p,sites_cons,u,if_neg (by decide),List.map_append,List.map_cons]
  congr 1
  rw [← scan_blocks h,scanBlocks]
  apply List.map_congr_left
  intro i m
  obtain ⟨_,r,n⟩ := clean_cols h
  exact scan_before ((sites_mem (E:=x.val.val) (i:=1) (by rw [List.drop_one]) (by rw [r];exact n)).mp m).2 e u

theorem next_smaller (nz : 0 < bs.length) (p : DoubleBlock d) (g : Gap G) (e : G.cols = bs ++ c :: cs)
    (l : board (c :: cs) < board (shift 1 (bs.length-1) d).cols) :
    stays 1 c = false ∧ scanAt G bs.length < d := by
  obtain ⟨t,r⟩ := (p.shifted (bs.length-1)).start
  have z : tokens c ≤ tokens doubleRoot := by
    rw [r] at l;exact (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun m => m.1.le)
  have y : tailAt G bs.length = .node (c :: cs) := by rw [tailAt,e,List.drop_left]
  have z' : scanAt G bs.length = Tree.map (down bs.length) (.node (c :: segment 1 cs)) := by
    rw [scanAt,y];rfl
  rcases shortest z with rfl|rfl|rfl
  · obtain ⟨us,u⟩ := p.start
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    refine ⟨rfl,?_⟩
    rw [z',← id d,u,Tree.map,treeMapCols_eq_map,List.map_cons,board_lt]
    exact List.Lex.rel List.Lex.nil
  · obtain ⟨us,u⟩ := p.start
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    have a : Tree.mapCol (down bs.length) lowRoot = lowRoot := by
      simp [Tree.mapCol,lowRoot,down,Tree.empty,Tree.map,Tree.mapCols];intro k;rw [k] at nz;contradiction
    refine ⟨rfl,?_⟩
    rw [z',← id d,u,Tree.map,treeMapCols_eq_map,List.map_cons,a,board_lt]
    exact List.Lex.rel (List.Lex.cons List.Lex.nil)
  refine ⟨rfl,?_⟩
  have m := g bs.length (double_at (by simp [e]))
  rw [y,shift,treeMap_map,Tree.map,treeMapCols_eq_map,Tree.node.injEq] at m
  have pre : doubleRoot :: segment 1 cs <+: doubleRoot :: cs := by
    obtain ⟨l,z⟩ := List.takeWhile_prefix (stays 1) (l:=cs)
    exact ⟨l,congrArg (doubleRoot :: ·) z⟩
  have take : (doubleRoot :: cs).take (doubleRoot :: segment 1 cs).length = doubleRoot :: segment 1 cs := by
    obtain ⟨l,z⟩ := pre
    exact (congrArg (List.take (doubleRoot :: segment 1 cs).length) z.symm).trans List.take_left
  have eq := congrArg (List.take (doubleRoot :: segment 1 cs).length) m
  rw [← List.map_take,take] at eq
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  apply (shift_lt_shift 1 (bs.length-1)).mp
  rw [z',shift,treeMap_map,Tree.map,treeMapCols_eq_map,eq,← id (shift 1 _ d),board_lt]
  exact (le_of_not_gt (pre.map tokens).le).trans_lt l

theorem floor_interval (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (p : DoubleBlock d) (g : Gap G) (l : x.val.val ≤ G) (t : G < adjoin x.val.val d) :
    floorAt d G = x.val.val := by
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [← id x.val.val,← id G,board_le] at l
  rw [adjoin,← id G,board_lt] at t
  obtain ⟨cs,e,b⟩ := board_interval l t
  cases cs with
  | nil =>
    rw [List.append_nil] at e
    rw [← id G,e,id];exact floor_high s u p
  | cons c cs =>
    have clean := ((strong_raw _).mp s).1
    obtain ⟨n,y⟩ := next_smaller (width_pos (R5Global.Ordinary.positive clean)) p g e b
    rw [floorAt,scan_append clean e n,List.takeWhile_append_of_pos (fun e m =>
      decide_eq_true (high_above s u p m).le),List.takeWhile_cons,if_neg (by simpa using y),
      List.append_nil,emit_blocks clean]
end R5ZSupportBT
