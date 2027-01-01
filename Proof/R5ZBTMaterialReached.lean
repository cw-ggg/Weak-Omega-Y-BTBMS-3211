import R5ZBTMaterialSuffix

/-! 排除首材料支撑中的双裸，得到一般达到性和全叶公式。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {i j p r : ℕ} {a : Column} {E F d : Forest} {bs cs ds : List Column} {x y : Cut}

theorem two_cut (std : IsStd E) (h : E.colAt (outer r) = some doubleRoot)
    (t : E.colAt (outer i) = some [(r,.empty),(r,.empty)]) (l : r < i) :
    after E (outer i) < shift r (i-r) (after E (outer r)) := by
  have p : parents E (outer i) = [r,r] := by rw [parents,t];rfl
  have m : outer i ∈ E.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have u : IsUpward E (outer i) 2 r := isUpward_iff_parents_D7.mpr
    ⟨m,by rw [p];exact le_rfl,by rw [p];simp⟩
  have e : Along E (outer i) 2 r := by rw [Along,cutStart,if_neg (by decide),p];exact .refl
  have g := native_cut std u (by simp [InLevel]) e (outer_resolve l)
  have y : pos (row E (outer r)) (query E (outer i) 2) = 2 := by
    rw [query,row,R5Z.Phys.raw,h,row,R5Z.Phys.raw,t]
    change cursor [Tree.empty,Tree.empty] (nu [Tree.empty,Tree.empty]) = 2
    simp [nu,cursor]
  rw [suffix,suffix,y,R5Z.Phys.raw,t,R5Z.Phys.raw,h,Option.getD_some,Option.getD_some,
    outer_num,ker_shift_node,List.map_cons,board_lt] at g
  rw [after,after,ker_shift_node,board_lt]
  exact ((List.cons_lt_cons_iff.mp g).resolve_left (lt_irrefl _)).2

theorem pair_strict (p : DoubleBlock d) (h : Admission x y d) (a : doublesAt d (i+1)) :
    Tree.node (d.cols.drop (i+2)) < shift 1 (i+1) (.node d.cols.tail) := by
  let A := x.val.val
  let r := A.cols.length
  have v : 0 < r := positive h.1
  have addr (j : ℕ) : spot A (outer j) = outer (r+j) := rfl
  have top : (adjoin A d).colAt (outer (r+(i+1))) = some [(r,.empty),(r,.empty)] := by
    rw [← addr,spot_col,show d.colAt (outer (i+1)) = _ from a,Option.map_some]
    have y : ren A 1 = r := ren_pos v 0
    change some [(ren A 1,Tree.empty),(ren A 1,Tree.empty)] = _
    rw [y]
  have cut := two_cut (original h) (first_col p A) top (by change r < r+(i+1);omega)
  obtain ⟨cs,g⟩ := p.start
  have t : outer 0 ∈ d.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr (by simp [Tree.colAt,Tree.forestAt,g])
  have t' : outer (i+1) ∈ d.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr
    (by rw [show d.colAt (outer (i+1)) = _ from a];rfl)
  have eq : shiftVal r (i+1) ∘ ren A = ren A ∘ shiftVal 1 (i+1) := by
    funext j;unfold ren off;change (shiftVal r (i+1)) (shiftVal 1 (r-1) j) = shiftVal 1 (r-1) (shiftVal 1 (i+1) j)
    unfold shiftVal;split_ifs <;> omega
  rw [← addr,← first_spot,after_spot _ t',after_spot _ t,show r+(i+1)-A.cols.length = i+1 by unfold r;omega] at cut
  have e (X : Forest) : shift r (i+1) (shift 1 (off A) X) = shift 1 (off A) (shift 1 (i+1) X) := by
    unfold shift;rw [treeMap_map,treeMap_map,eq]
  rw [e,shift_lt_shift] at cut
  change Tree.node (d.cols.drop (i+2)) < shift 1 (i+1) (.node (d.cols.drop 1)) at cut
  rw [List.drop_one] at cut;exact cut

theorem high_primary (u : Supplied d) (e : best d = primary d) : doubleRoot ∉ (support d).cols := by
  obtain ⟨p,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨g,b⟩ := best_shape h
  obtain ⟨⟨ds,k⟩,_,r⟩ := cut_spec p g b
  change (support d).cols ++ ds = _ at k
  intro m
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp m
  have l := (List.getElem?_eq_some_iff.mp y).1
  cases i with
  | zero => simp [support,floorAt,Tree.cols,doubleRoot,lowRoot] at y
  | succ i =>
    have z := r _ (Nat.zero_lt_succ i) l
    have q : (best d).cols[i+1]? = some doubleRoot := by rw [← k,List.getElem?_append_left l];exact y
    rw [Enough,tailAt,e,primary,material,rooted,Tree.cols,List.drop_succ_cons,Nat.succ_sub_one] at z
    rw [e,primary,material,rooted,Tree.cols,List.getElem?_cons_succ] at q
    obtain ⟨a,v⟩ := expose p (proper_tail p h).sandwich q z
    exact (pair_strict p h a).not_ge v

theorem reached (u : Supplied d) : Reached d := by
  rcases dichotomy u with h|e
  · exact h
  refine .inl ⟨high_primary u e,?_⟩
  obtain ⟨p,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  apply le_trans _ (lifted p h)
  have l : support d ≤ primary d := by
    have t := support_prefix u
    rw [e] at t
    rw [← node_cols (support d),← node_cols (primary d),board_le];exact le_of_not_gt (t.map tokens).le
  rcases l.eq_or_lt with k|k
  · rw [k]
  exact le_of_lt (lift_strict rfl rfl k)

theorem data (u : Supplied d) : ZoneData d := ⟨u,standard u,upper u,reached u⟩

theorem leaves (u : Supplied d) : LeafFormula Occurs d := leaf_formula u (standard u) (upper u) (reached u)

theorem strict (u : Supplied d) : strictSupport d = readSupport d := read_strict (standard u) (leaves u)
end R5ZBTMaterial
