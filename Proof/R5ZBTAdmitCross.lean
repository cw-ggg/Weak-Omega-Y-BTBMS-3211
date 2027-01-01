import R5ZBTAdmitMount
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open R5ZBTZone
variable {b t : Forest} {w u : List Forest}

/-- 任一夹在支撑和接入表之间的原生名字，已含支撑的所有列。 -/
theorem native_between (l : support d ≤ x.val.val) (h : x.val.val < adjoin (support d) d) :
    Native (support d) := by
  rw [← node_cols (support d),← node_cols x.val.val,board_le] at l
  rw [adjoin,← node_cols x.val.val,board_lt] at h
  obtain ⟨_,e,_⟩ := board_interval l h
  obtain ⟨a,f,_⟩ := prefix_cut e
  exact ⟨a,by rw [f,node_cols]⟩

theorem native_reached (s : Standard d) (u : Upper d) (r : Reached d) :
    Native (support d) ∨ (doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d) := by
  rcases r with h|⟨v,m,k⟩
  · exact .inr h
  obtain ⟨x,rfl⟩ := s v m
  exact .inl (native_between k (u _ m))

theorem primary_high (p : DoubleBlock d) (h : A.cols.head? = some []) (l : lift A ≤ d) : A ≤ primary d := by
  rw [← primary_lift h,primary,primary,material,material,rooted_le,remove_le]
  apply le_trans _ (remove_le.mp le_rfl)
  obtain ⟨cs,e⟩ := p.start
  rw [lift,← node_cols d,board_le,e] at l
  rw [lift,Tree.cols,List.tail_cons,e,List.tail_cons,board_le]
  exact ((cons_cases (show tokens doubleRoot :: _ ≤ tokens doubleRoot :: _ from l)).resolve_left
    (lt_irrefl _)).2

theorem high_empty (p : Supplied d) (a : doubleRoot ∉ (support d).cols)
    (l : lift (support d) ≤ d) : strictSupport d = [] := by
  obtain ⟨_,x,y,h⟩ := supplied_iff.mp p
  have g : [] ∉ (support d).cols.tail := by
    intro z;apply p.strong.1.2;rw [R4Validity.columns,← List.map_tail]
    exact List.mem_map.mpr ⟨_,z,rfl⟩
  have b : doubles (support d) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b m
    obtain ⟨w,k⟩ := List.mem_filter.mp m
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp w
    obtain ⟨hi,c,e,j⟩ := (sites_mem (E:=support d) (i:=1) (by rw [List.drop_one]) g).mp t
    obtain ⟨ds,r⟩ := support_prefix p
    have z : (best d).cols[i]? = some c := by
      rw [← r,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1];exact e
    have q := best_gap h _ ⟨_,z,j⟩
    have f := congrArg (fun F : Forest => F.cols.head?) q
    obtain ⟨i0,e0⟩ := List.getElem?_eq_some_iff.mp z
    rw [shift,ker_map_cols,ker_map_cols,tailAt,Tree.cols,List.drop_eq_getElem_cons i0,e0,List.map_cons,
      List.map_cons,List.head?_cons,List.head?_cons] at f
    rw [isDouble,decide_eq_true_eq,block,trim,normal_cons e] at k
    change some (Tree.mapCol (fun p => p-(i-1)) c) = some doubleRoot at k
    have v := congrArg (Tree.mapCol (fun p => p-(i-1))) (Option.some.inj f)
    rw [treeMapCol_map,show (fun p => p-(i-1)) ∘ shiftVal 1 (i-1) = id by
      funext n;simp only [Function.comp_apply,shiftVal,id_eq];split <;> omega,
      treeMapCol_eq_map] at v
    simp [treeMap_id] at v
    rw [v,Option.some.inj k,double_shift] at f
    exact a (List.mem_of_getElem? (e.trans f.symm))
  rw [strictSupport,letters,b,high,cut,List.idxOf_eq_length_iff.mpr a,List.take_length,node_cols]
  split
  · rw [prepend,List.takeWhile_cons,if_neg (by simpa using l)]
  rfl

theorem primary_first (p : DoubleBlock d) (s : Strong x.val.val)
    (k : letters x.val.val = b :: w) (l : d ≤ b) : primary d ≤ x.val.val := by
  obtain ⟨_,f,g⟩ := primary_sandwich s k
  exact (primary_mono p (letters_block s (by rw [k];exact .head _)) l).trans (f.trans g)

/-- 只要达到性与整片上下界可用，严格支撑的叶公式不再另需支撑原生性。 -/
theorem leaf_formula (p : Supplied d) (s : Standard d) (u : Upper d) (r : Reached d) :
    LeafFormula Occurs d := by
  rcases native_reached s u r with n|⟨a,l⟩
  · exact formula p n s u r
  have k := high_empty p a l
  refine ⟨fun e h => ⟨epsilon s h,(absent p.1.1 h).1,?_⟩,.inl k⟩
  obtain ⟨b,w,f⟩ := List.exists_cons_of_ne_nil (letters_nonempty (epsilon s h))
  by_cases t : d < b
  · obtain ⟨v,m,j⟩ := contained s h
    have n := native_between ((primary_high p.1 rfl l).trans (primary_first p.1 (epsilon s h).1 f t.le))
      (j.trans_lt (u _ m))
    exact (formula p n s u r).1 e h |>.2.2
  rw [above,f,List.takeWhile_cons,if_neg (mt of_decide_eq_true t),k]

theorem read_support (p : Supplied d) (s : Standard d) (u : Upper d) (r : Reached d) :
    strictSupport d = readSupport d := read_strict s (leaf_formula p s u r)

abbrev ZoneData (d : Forest) := Supplied d ∧ Standard d ∧ Upper d ∧ Reached d

theorem ZoneData.split (h : ZoneData d) : Native (support d) ∨
    (strictSupport d = [] ∧ support d ≤ primary d) := by
  obtain ⟨p,s,u,r⟩ := h
  rcases native_reached s u r with n|⟨a,l⟩
  · exact .inl n
  exact .inr ⟨high_empty p a l,primary_high p.1 rfl l⟩
end R5ZBTAdmit
