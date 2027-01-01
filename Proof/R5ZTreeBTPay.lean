import R5ZTreeBTTail
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

namespace Site
open R5ZBTAdmit
variable {x y : Cut} {o z a b : ColAddr} {A F G : Forest} {i k q j : ℕ} {W : List Key}
variable (u : Site x z p d)

open R5ZPaste
include u

theorem pay (s : Strong x.val.val) (m : a ∈ d.colAddrs)
    (n : k = (parents d a).length)
    (path : Chain d a (R5ZBTAdmit.due d a k) (R5ZBTAdmit.start d a k) 0) :
    material (a.num 0+1) (after d a) ≤ x.val.val := by
  have len : k = (parents x.val.val (loc z a)).length := by
    rcases Nat.eq_zero_or_pos (a.num 0) with f|v
    · rw [n,zero_addr f,root_loc,parents,parents,first_root u.block,u.col];rfl
    rw [u.ps m v,List.length_map,n]
  have v : 0 < (loc z a).num 0 := by have := u.lt;rw [loc,num];omega
  have k0 : 0 < k := by
    rw [n,parents,List.length_map,← R5Z.Phys.raw]
    apply List.length_pos_of_ne_nil
    rcases Nat.eq_zero_or_pos (a.num 0) with f|b
    · rw [zero_addr f,R5Z.Phys.raw,first_root u.block];exact List.cons_ne_nil _ _
    have g := u.high m b;intro t;rw [t] at g;contradiction
  have up : IsUpward x.val.val (loc z a) k 0 := isUpward_iff_parents_D7.mpr
    ⟨u.at_mem m,len.le,by intro i e;rw [List.getElem?_eq_none len.ge] at e;contradiction⟩
  have route : Along x.val.val (loc z a) k 0 := by
    rcases Nat.eq_zero_or_pos (a.num 0) with f|b
    · rw [n,zero_addr f,root_loc,Along,cutStart,parents,first_root u.block,parents,u.col];exact .refl
    have y := query_nonempty k0 len.le
    rw [u.query_at m k] at y
    exact u.along m b (.inl (fun e => y (by rw [e];rfl))) path
  have g := native_cut x.val.property up (fun h => (k0.ne' h).elim) route (root_resolve v)
  have f := head_empty ((strong_raw _).mp s).1
  have root : x.val.val.colAt (outer 0) = some [] := by rw [List.head?_eq_getElem?] at f;exact f
  rw [parents,List.length_map,← R5Z.Phys.raw] at len
  rw [suffix,suffix,List.drop_eq_nil_of_le len.ge,R5Z.Phys.raw,root,Option.getD_some,List.drop_nil,
    Nat.sub_zero,ker_shift_node,List.map_cons,board_lt] at g
  change tokens [] :: board _ < tokens [] :: board _ at g
  have t := ((List.cons_lt_cons_iff.mp g).resolve_left (lt_irrefl _)).2
  change board _ < board (List.map _ (x.val.val.cols.drop 1)) at t
  rw [List.drop_one] at t
  have q : shift 1 (z.num 0-1) (after d a) ≤ shift 0 ((loc z a).num 0) (.node x.val.val.cols.tail) := by
    rw [after,ker_shift_node,ker_shift_node,← u.follow_at m,board_le]
    exact le_trans (le_of_not_gt ((List.takeWhile_prefix (stays (z.num 0))).map tokens).le) t.le
  rw [u.num_eq,inc,shiftVal,if_pos (by omega)] at q
  have eq := gap_comp (x:=0) (u:=1) (z:=a.num 0+1) (z.num 0-1) (by decide) (by omega)
    (.node x.val.val.cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at eq
  rw [← eq] at q
  exact (material_le f).mpr (le_of_not_gt fun t => q.not_gt ((shift_lt_shift _ _).mpr t))

theorem first (s : Strong x.val.val) : primary d ≤ x.val.val := by
  have t : outer 0 ∈ d.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr (by rw [first_root u.block];rfl)
  have h := u.pay s t (k:=2) (by rw [parents,first_root u.block];rfl) (by
    rw [R5ZBTAdmit.start,parents,first_root u.block];exact .refl)
  rw [after,follow,outer,Tree.forestAt,Option.getD_some,List.drop_one] at h;exact h

theorem zero_cut (s : Strong x.val.val) (b : Strong y.val.val) (l : x.val.val < y.val.val)
    (up : Up y.val.val d a k 0) (v : InL (hat y.val.val d a k 0))
    (path : Chain d a (R5ZBTAdmit.due d a k) (R5ZBTAdmit.start d a k) 0) :
    Predict y.val.val d a k 0 := by
  let T := adjoin y.val.val d
  let c := spot y.val.val a
  obtain ⟨m,n,g⟩ := isUpward_iff_parents_D7.mp up
  have r := (spot_mem _ _ _).mp m
  have ne : R5Z.Phys.raw T c ≠ [] := by
    rw [show T = _ from rfl,show c = _ from rfl,spot_raw,treeMapCol_eq_map,ne_eq,List.map_eq_nil_iff]
    rcases Nat.eq_zero_or_pos (a.num 0) with e|e
    · rw [zero_addr e,R5Z.Phys.raw,first_root u.block];exact List.cons_ne_nil _ _
    have h := u.high r e;intro e;rw [e] at h;contradiction
  have eq := n.eq_or_lt.resolve_right (fun h => Nat.not_lt_zero _ (g _ (List.getElem?_eq_getElem h)))
  rw [spot_parents,List.length_map] at eq
  have lt := (u.pay s r eq path).trans_lt (l.trans_le
    (prefix_le (G:=T) (List.prefix_append _ _)))
  have y0 := cap_positive (empty_head b d) m ne
  have less := rest_smaller r
  have z1 : mu (material (a.num 0+1) (after d a)) < R5ZBTAdmit.bound T c := by
    unfold R5ZBTAdmit.bound T c;rw [spot_suffix,shift,mu_map];omega
  have e := first_empty (empty_head b d) (show 0 < R5ZBTAdmit.bound T c by omega)
  apply root_predict (u.legal b) up v e
  have g := (shift_lt_shift 1 (off y.val.val)).mpr (material_lt e (short_prefix lt z1))
  have eq := gap_comp (x:=0) (u:=1) (z:=a.num 0+1) (off y.val.val) (by decide) (by omega)
    (.node (safePrefix T (R5ZBTAdmit.bound T c)).cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at eq
  rw [eq,← after_spot _ r,← pos_num (R5ZBTAdmit.positive b)] at g;exact g
end Site
end R5ZTreeBT
