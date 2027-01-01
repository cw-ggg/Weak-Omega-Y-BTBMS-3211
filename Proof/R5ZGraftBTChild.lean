import R5ZGraftBTInner

/-! 新入口首笔比较同胞，第二笔比较整枚母块，整列之后只需归零付款。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
theorem child_test (s : Strong x.val.val) (t : 2 < width x.val.val) (u : Supplied e) (l : best e ≤ x.val.val)
    (v : a.num 0 ≠ 0) (up : IsUpward (star x.val.val e) (spot x.val.val a) k q)
    (path : Along (star x.val.val e) (spot x.val.val a) k q) (res : (spot x.val.val a).resolve 0 q = some o) :
    test (star x.val.val e) (spot x.val.val a) o k q := by
  have f := (spot_end u.1 x.val.val a).2 v
  have y : IsUpward (adjoin x.val.val e) (spot x.val.val a) k q := by
    rw [IsUpward,← f];exact up
  have h := R5ZBTAdmit.positive s
  obtain ⟨m,n,w⟩ := isUpward_iff_parents_D7.mp y
  have z : query (adjoin x.val.val e) (spot x.val.val a) k ≠ [] ∨ width x.val.val < q := by
    cases k with
    | zero =>
      obtain ⟨p,b,r⟩ := spot_high s u v ((spot_mem _ _ _).mp m)
      exact .inr (r.trans_lt (w _ b))
    | succ => exact .inl (query_nonempty (by omega) n)
  have g : query (star x.val.val e) (spot x.val.val a) k = query (adjoin x.val.val e) (spot x.val.val a) k := by
    rw [query,R5Z.Phys.row,R5Z.Phys.raw,f];rfl
  have b := (edited s t u).down_at f (by rw [g];exact z.imp_right (t.trans ·)) path
  obtain ⟨i,rfl,_⟩ := lower_along h (R5ZBTAdmit.valid s u).1 (fun y => (v y).elim) b
  cases i with
  | zero =>
    obtain rfl := Option.some.inj (res.symm.trans (root_resolve (ColAddr.resolve_lt res)))
    exact star_zero s u l up y b
  | succ i =>
    have lt := ColAddr.resolve_lt res
    rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
    obtain ⟨o',r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
    obtain rfl := Option.some.inj (res.symm.trans (by rw [ren_pos h];exact spot_resolve _ r))
    have ne : o'.num 0 = 0 → query (adjoin x.val.val e) (spot x.val.val a) k ≠ [] := by
      intro e0;apply z.resolve_right
      rw [ren_pos h,← ColAddr.resolve_num r,e0,Nat.add_zero];exact lt_irrefl _
    rw [test,g,changed_drop u.1 _ _ ne,suffix,R5Z.Phys.raw,f,(spot_end u.1 _ _).1]
    exact inner s u y b r

theorem first_test (ne : cs ≠ []) (w : Barrier F cs) (l : 2 < q) (h : q < width F) :
    test (add F cs) (outer (width F)) (outer q) 0 q := by
  rw [test,query,cutQuery_zero,R5Z.BT.pos,cursor_nil_right,outer_num]
  have eq (i) (t : i < width (add F cs)) : suffix (add F cs) (outer i) 0 = .node ((add F cs).cols.drop i) := by
    rw [suffix,List.drop_zero,R5Z.Phys.raw,List.drop_eq_getElem_cons t]
    change Tree.node (((add F cs).cols[i]?).getD [] :: _) = _
    rw [List.getElem?_eq_getElem t];rfl
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have t : width F < width (add F (c::cs)) := by simp [R5ZTreeBT.width,Tree.cols]
    rw [eq _ t,eq _ (h.trans t),add,Tree.cols,List.drop_left,List.drop_append_of_le_length h.le,
      ker_shift_node,List.map_append,board_le]
    exact (w.2 q q l le_rfl h).trans (le_of_not_gt ((List.prefix_append _ _).map tokens).le)

theorem pair_query (b : E.colAt (outer i) = some (pair 2)) (st : E.colAt (outer 2) = some doubleRoot) :
    R5Z.BT.pos (R5Z.Phys.row E (outer 2)) (query E (outer i) 1) = 1 := by
  rw [query,R5Z.Phys.row,R5Z.Phys.raw,st,R5Z.Phys.row,R5Z.Phys.raw,b]
  change cursor [Tree.empty,Tree.empty] unitQ = 1;simp [unitQ,cursor,cursor_nil_right]

theorem second_test (t : 2 < width F) (u : DoubleBlock e) (v : DoubleBlock d)
    (eq : star F e = adjoin (anchor n).val.val d) (l : e < d) :
    test (star F e) (outer (width F)) (outer 2) 1 2 := by
  have b := enter F e
  have a : (star F e).colAt (outer 2) = some doubleRoot := by rw [eq,← length_two n,first_col v]
  have z : follow (star F e) (outer (width F)) = (rem (width F) e).cols := by
    change List.drop (F.cols.length+1) (F.cols ++ chunk (width F) e) = _
    rw [← List.drop_drop,List.drop_left];rfl
  have y : follow (star F e) (outer 2) = (rem 2 d).cols := by
    rw [eq,written _ v];change List.drop 3 (_ ++ _) = _;rw [R5ZTreeBT.width,shape];rfl
  have m := (rem_lt (by decide : 0 < 2) t.le u v).mpr l
  rw [test,pair_query b a,
    suffix,suffix,R5Z.Phys.raw,R5Z.Phys.raw,b,a,z,y,outer_num,ker_shift_node,List.map_cons,board_le]
  apply List.cons_le_cons
  have z := (board_le _ _).mp (show Tree.node (rem (width F) e).cols ≤ shift 2 (width F-2) (.node (rem 2 d).cols) by rw [node_cols,node_cols];exact m.le)
  rw [treeMapCols_eq_map] at z;exact z

theorem gate (s : Strong x.val.val) (t : 2 < width x.val.val) (u : Supplied e)
    (w : Barrier x.val.val (chunk (width x.val.val) e)) (l : best e ≤ x.val.val)
    (v : DoubleBlock d) (eq : star x.val.val e = adjoin (anchor n).val.val d) (lt : e < d)
    (up : IsUpward (star x.val.val e) (outer (width x.val.val)) k q)
    (path : Along (star x.val.val e) (outer (width x.val.val)) k q)
    (res : (outer (width x.val.val)).resolve 0 q = some o) :
    test (star x.val.val e) (outer (width x.val.val)) o k q := by
  have r := ColAddr.resolve_lt res;rw [outer_num] at r
  obtain rfl := Option.some.inj (res.symm.trans (outer_path.mpr r))
  have b := enter x.val.val e
  obtain ⟨_,j,h⟩ := isUpward_iff_parents_D7.mp up
  rw [parents,b] at j h
  have y := path_le (edited s t u).V path
  cases k with
  | zero => exact first_test (List.cons_ne_nil _ _) w (h 2 rfl) r
  | succ k =>
    rw [cutStart,if_neg (by omega),parents,b] at y
    cases k with
    | zero =>
      change q ≤ 2 at y
      have z : 0 < q := h 0 rfl
      have q2 : q = 2 := by
        rcases y.eq_or_lt with qq|ll
        · exact qq
        have g := to_along path rfl
        rw [cutStart,if_neg (by decide),parents,b] at g
        obtain ⟨i,f,a⟩ := g.cases_head.resolve_left (show 2 ≠ q by omega)
        obtain ⟨o,eqo,k⟩ := (read_edge _ _ _ _ _).mp f
        obtain rfl := Option.some.inj (eqo.symm.trans (outer_path.mpr t))
        have m : (star x.val.val e).colAt (outer 2) = some doubleRoot := by rw [eq,← length_two n,first_col v]
        change R5Z.BT.g (R5Z.Phys.row _ (outer 2)) _ = _ at k
        rw [read_g,pair_query b m,parents,m] at k
        have qi := path_le (edited s t u).V a
        obtain rfl := Option.some.inj (show some 0 = some i from k);omega
      subst q;exact second_test t u.1 v eq lt
    | succ k =>
      change k+1+1 ≤ 2 at j
      obtain rfl : k = 0 := by omega
      change q ≤ 0 at y
      obtain rfl := Nat.eq_zero_of_le_zero y
      rw [← first_spot] at up ⊢
      apply star_zero s u l up
      · rw [Up,IsUpward,first_spot,first_col u.1];rfl
      rw [first_spot,Along,cutStart,if_neg (by decide),parents,first_col u.1];exact .refl
end R5ZGraftBT
