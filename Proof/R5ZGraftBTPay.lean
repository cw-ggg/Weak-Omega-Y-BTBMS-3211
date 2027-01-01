import R5ZGraftBTWall

/-! 支付到 0 时，单个独立分量连同可能的末裸仍不超过旧强表。 -/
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
theorem low_pay (s : Strong F) (t : 2 < width F) (l : y.val.val < F)
    (b : (appendV F y.val.val).colAt (outer (width F+i)) = some (bare 2)) :
    mat (appendV F y.val.val) (outer (width F+i)) ≤ F := by
  let cs := paintAll (width F) 2 y.val.val.cols
  change (F.cols ++ cs)[F.cols.length+i]? = some (bare 2) at b
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at b
  obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp b
  have a : cs = cs.take i ++ bare 2 :: cs.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop i cs,List.drop_eq_getElem_cons h,e]
  obtain ⟨z,v,k,ds,g,r⟩ := component (x:=y) t a
  rw [List.length_take,min_eq_left h.le] at g
  have m : ds = [] ∨ ∃ c ts, ds = c::ts ∧ stays (width F+i) c = false := by
    rcases r with rfl|⟨u,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,_,rfl,decide_eq_false (show ¬ width F+i ≤ 2 by omega)⟩
  have zy : z.val.val ≤ y.val.val := le_of_not_gt fun e => k.not_gt ((R5TriProbe.compare _ _).mpr e)
  rw [mat,outer_num,after]
  change material _ (.node ((F.cols ++ cs).drop (F.cols.length+i+1))) ≤ F
  rw [Nat.add_assoc,← List.drop_drop,List.drop_left,g]
  exact (piece_bounds v m).2.trans (extra_bound v s (zy.trans_lt l))

theorem first_bare (h : History F es) (y : E.colAt (outer q) = F.colAt (outer q))
    (b : E.colAt (outer i) = some (bare 2)) (v : 2 < q) (l : q < width F) : test E (outer i) (outer q) 0 q := by
  have t : ∃ d, F.colAt (outer q) = some d ∧ tokens (pair 2) ≤ tokens d := by
    rcases h q v l with ⟨d,ds,e,a⟩|⟨d,_,ds,e⟩
    · exact ⟨_,(here (E:=F) (z:=outer q) e).1,a.le⟩
    exact ⟨_,(here (E:=F) (z:=outer q) (show F.cols.drop q = pair 2 :: _ from e.symm)).1,le_rfl⟩
  obtain ⟨d,z,a⟩ := t
  have w : tokens (bare 2) < tokens d := lt_of_lt_of_le (show tokens (bare 2) < tokens (pair 2) from List.Lex.cons List.Lex.nil) a
  have u := col_lt q ((outer i).num 0-q) w
  have f : Tree.mapCol (shiftVal q ((outer i).num 0-q)) (bare 2) = bare 2 := by
    simp [bare,treeMapCol_eq_map,Tree.empty,Tree.map,Tree.mapCols,shiftVal,show ¬ q ≤ 2 by omega]
  rw [f] at u
  rw [test,query,cutQuery_zero,R5Z.BT.pos,cursor_nil_right,suffix,suffix,R5Z.Phys.raw,b,
    R5Z.Phys.raw,y,z,Option.getD_some,Option.getD_some,List.drop_zero,List.drop_zero,ker_shift_node,
    List.map_cons,board_le]
  exact le_of_lt (List.Lex.rel u)

theorem bare_test (root : F.colAt (outer 0) = some []) (s : Strong F) (st : Stripe F 2) (t : 2 < width F) (l : y.val.val < F)
    (hist : History F es) (ok : InL (appendV F y.val.val)) (low : q < width F)
    (b : (appendV F y.val.val).colAt (outer (width F+i)) = some (bare 2))
    (up : IsUpward (appendV F y.val.val) (outer (width F+i)) k q)
    (path : Along (appendV F y.val.val) (outer (width F+i)) k q) :
    test (appendV F y.val.val) (outer (width F+i)) (outer q) k q := by
  obtain ⟨_,k0,g⟩ := isUpward_iff_parents_D7.mp up
  rw [parents,b] at k0 g
  change k ≤ 1 at k0
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact first_bare hist (left_col (show Left F (outer q) from low)) b (g _ rfl) low
  have y0 := weak_stripe st t y.val.val
  have h := to_along path rfl
  rw [cutStart,if_neg (by decide),parents,b] at h
  rcases h.cases_head with eq|⟨j,f,w⟩
  · change 2 = q at eq;subst q
    rw [test,single_query b y0,suffix,suffix,R5Z.Phys.raw,b,R5Z.Phys.raw,y0.2.1,ker_shift_node,board_le]
    exact le_of_lt (List.Lex.rel List.Lex.nil)
  obtain ⟨o,r,z⟩ := (read_edge _ _ _ _ _).mp f
  change (outer (width F+i)).resolve 0 2 = some o at r
  obtain rfl := Option.some.inj (r.symm.trans (outer_path.mpr (t.trans_le (Nat.le_add_right _ _))))
  rw [read_g,single_query b y0,parents,y0.2.1] at z
  have lq := path_le ok.1 w
  obtain rfl := Option.some.inj (show some 0 = some j from z)
  obtain rfl := Nat.eq_zero_of_le_zero lq
  have a : (appendV F y.val.val).colAt (outer 0) = some [] := by
    rw [appendV,left_col (show Left F (outer 0) from (Nat.zero_le _).trans_lt t),root]
  apply root_test a (by rw [List.head?_eq_getElem?];exact a) up
  exact (low_pay s t l b).trans (R5ZPaste.prefix_le (List.prefix_append _ _))
end R5ZGraftBT
