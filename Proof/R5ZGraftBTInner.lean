import R5ZGraftBTStar

/-! 孩子内部保留正父付款的严格比较。归零付款使用独立孩子的材料界。 -/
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
theorem inner (s : Strong x.val.val) (u : Supplied e) (up : Up x.val.val e a k (i+1))
    (path : Along (adjoin x.val.val e) (spot x.val.val a) k (ren x.val.val (i+1)))
    (t : a.resolve 0 i = some o) :
    test (adjoin x.val.val e) (spot x.val.val a) (spot x.val.val o) k (ren x.val.val (i+1)) := by
  obtain ⟨_,b,y,g⟩ := R5ZPaste.supplied_iff.mp u
  have h := R5ZBTAdmit.positive s
  have l := R5ZBTAdmit.positive g.1
  have n : a.num 0 = 0 → k ≠ 0 := by have := ColAddr.resolve_lt t;omega
  obtain ⟨j,eq,ch⟩ := lower_along h (R5ZBTAdmit.valid s u).1 n path
  obtain rfl := (ren_ord _).injective eq
  have w := up_transfer b.val.val up
  have m := (spot_mem _ _ _).mp (isUpward_iff_parents_D7.mp w).1
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp t).1
  have lev : InLevel (spot b.val.val a) k (ren b.val.val (i+1)) := by
    rintro rfl
    obtain ⟨q,f,_⟩ := spot_high g.1 u (by have := ColAddr.resolve_lt t;omega) m
    exact first_level (std_inL (original g)).2.1 f ((isUpward_iff_parents_D7.mp w).2.2 _ f).le rfl
  have z := native_cut (original g) w lev (raise_along l n ch)
    (o:=spot b.val.val o) (by rw [ren_pos l];exact spot_resolve _ t)
  have eq (A : Forest) (p : Present A) (G : Forest) : shift (ren A (i+1)) ((spot A a).num 0-ren A (i+1)) (shift 1 (off A) G) =
      shift 1 (off A) (shift (i+1) (a.num 0-i) G) := by
    rw [pos_num p,show ren A (i+1) = i+1+off A from rfl,shift,shift,shift,shift,treeMap_map,treeMap_map]
    congr 1;funext n;simp only [shiftVal,Function.comp_apply];split_ifs <;> omega
  rw [R5Z.BT.pos,spot_keys l,spot_query l,changeQ,changeQ,cursor_map (kappa_strictMono _ _ _),Site.shifted m,
    Site.shifted mo,eq _ l,shift_lt_shift] at z
  rw [test,R5Z.BT.pos,spot_keys h,spot_query h,changeQ,changeQ,cursor_map (kappa_strictMono _ _ _),Site.shifted m,
    Site.shifted mo,eq _ h]
  exact shift_le_shift_D3 _ _ z.le

theorem root_test (e : E.colAt (outer 0) = some []) (b : E.cols.head? = some [])
    (up : IsUpward E c k 0) (h : mat E c ≤ E) : test E c (outer 0) k 0 := by
  obtain ⟨_,l,f⟩ := isUpward_iff_parents_D7.mp up
  have eq := l.eq_or_lt.resolve_right fun t => Nat.not_lt_zero _ (f _ (List.getElem?_eq_getElem t))
  rw [parents,List.length_map,← R5Z.Phys.raw] at eq
  rw [test,suffix,suffix,List.drop_eq_nil_of_le eq.ge,R5Z.Phys.raw,e,Option.getD_some,List.drop_nil,
    Nat.sub_zero,ker_shift_node,List.map_cons,board_le]
  apply List.cons_le_cons
  rw [mat,material_le b,after,ker_shift_node,board_le] at h
  change board _ ≤ board ((E.cols.drop 1).map _)
  rwa [List.drop_one]

theorem star_zero (s : Strong x.val.val) (u : Supplied e) (l : best e ≤ x.val.val)
    (up : IsUpward (star x.val.val e) (spot x.val.val a) k 0) (y : Up x.val.val e a k 0)
    (path : Along (adjoin x.val.val e) (spot x.val.val a) k 0) :
    test (star x.val.val e) (spot x.val.val a) (outer 0) k 0 := by
  have h := R5ZBTAdmit.positive s
  have b : (star x.val.val e).colAt (outer 0) = some [] := by
    rw [star,left_col (show Left x.val.val (outer 0) from h)]
    have r := head_empty ((strong_raw _).mp s).1;rw [List.head?_eq_getElem?] at r;exact r
  apply root_test b (by rw [List.head?_eq_getElem?];exact b) up
  rw [mat,after,(spot_end u.1 _ a).1,← after,← mat,mat_spot s ((spot_mem _ _ _).mp (isUpward_iff_parents_D7.mp y).1)]
  exact ((paid s u y path).trans l).trans (R5ZPaste.prefix_le (List.prefix_append _ _))

theorem changed_drop (u : DoubleBlock e) (F : Forest) (W : List Key) (ne : o.num 0 = 0 → W ≠ []) :
    suffix (star F e) (spot F o) (R5Z.BT.pos (R5Z.Phys.row (star F e) (spot F o)) W) =
      suffix (adjoin F e) (spot F o) (R5Z.BT.pos (R5Z.Phys.row (adjoin F e) (spot F o)) W) := by
  rw [suffix,suffix,(spot_end u F o).1,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw]
  by_cases g : o.num 0 = 0
  · rw [zero_addr g,first_spot,enter,first_col u]
    congr 2
    change (pair 2).drop (cursor [Tree.empty,Tree.empty] W) = doubleRoot.drop (cursor [Tree.empty,Tree.empty] W)
    cases h : cursor [Tree.empty,Tree.empty] W with
    | zero => exact (Site.cursor_pair (ne g) h).elim
    | succ => rfl
  rw [(spot_end u F o).2 g]
end R5ZGraftBT
