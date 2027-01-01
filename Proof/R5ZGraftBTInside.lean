import R5ZGraftBTWeak

/-! 普通尾内的付款由原生尾的严格比较推出。按是否已读槽位区分首列的填根规则。 -/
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

theorem weak_raw (t : 2 < width F) (ok : InL (appendV F v)) (m : a ∈ v.colAddrs) :
    R5Z.Phys.raw (appendV F v) (spot F a) = paint (width F) 2 (R5Z.Phys.raw v a) := by
  have k := (framed t v).raw ok m;rw [outer_num] at k;exact k

theorem weak_lift (t : 2 < width F) (ok : InL (appendV F v)) (m : a ∈ v.colAddrs)
    (mo : o ∈ v.colAddrs) (l : k ≤ (parents v a).length) (h : 0 < a.num 0)
    (w : suffix v a k < shift q (a.num 0-q) (suffix v o (R5Z.BT.pos (R5Z.Phys.row v o) (query v a k)))) :
    test (appendV F v) (spot F a) (spot F o) k (q+width F) := by
  have y := ((framed t v).target h l).2
  have g := (framed t v).source ok mo l
  dsimp only at g
  rw [outer_num] at y g
  rw [test,suffix,suffix,y,g,weak_raw t ok m,dropped,weak_follow t ok m,weak_follow t ok mo,
    ker_shift_node,List.map_cons,spot,num,outer_num,Nat.add_sub_add_right,shift_face t,board_le]
  rw [suffix,suffix,ker_shift_node,List.map_cons,board_lt] at w
  rcases List.cons_lt_cons_iff.mp w with b|⟨b,r⟩
  · exact le_of_lt (List.Lex.rel (face_order t k b))
  rw [tokens_inj b];apply List.cons_le_cons
  have z := painted t r
  have eq : (paintAll (width F) 2 (follow v o)).map (Tree.mapCol (shiftVal (q+width F) (a.num 0-q))) =
      paintAll (width F) 2 ((follow v o).map (Tree.mapCol (shiftVal q (a.num 0-q)))) := by
    rw [paintAll,paintAll,List.map_map,List.map_map]
    exact List.map_congr_left (fun b _ => shift_paint t q (a.num 0-q) b)
  rw [eq];exact z.le

theorem inside (t : 2 < width F) (ok : InL (appendV F v)) (std : IsStd v)
    (up : IsUpward (appendV F v) (spot F a) k (q+width F))
    (path : Along (appendV F v) (spot F a) k (q+width F)) (res : a.resolve 0 q = some o) :
    test (appendV F v) (spot F a) (spot F o) k (q+width F) := by
  obtain ⟨m,l,h⟩ := isUpward_iff_parents_D7.mp up
  rw [weak_mem] at m
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp res).1
  have b := (framed t v)
  have r := ColAddr.resolve_lt res
  have y : 0 < a.num 0 := by omega
  have g : IsUpward v a k q := by
    apply isUpward_iff_parents_D7.mpr;refine ⟨m,?_⟩
    by_cases z : R5Z.Phys.raw v a = []
    · rw [parents,← R5Z.Phys.raw,weak_raw t ok m,z,paint_nil] at l
      change k ≤ 1 at l
      have h : k = 0 := by
        by_contra! e;obtain rfl : k = 1 := by omega
        have w := path_le ok.1 path
        rw [cutStart,if_neg (by decide),parents,← R5Z.Phys.raw,weak_raw t ok m,z,paint_nil] at w
        change q+width F ≤ 2 at w;omega
      rw [h,parents,← R5Z.Phys.raw,z];exact ⟨le_rfl,by simp⟩
    have w := b.ps z
    rw [outer_num] at w
    rw [w,List.length_map] at l;rw [w,List.getElem?_map] at h
    exact ⟨l,fun i e => Nat.lt_of_add_lt_add_right (h (i+width F) (by rw [e];rfl))⟩
  have n := (isUpward_iff_parents_D7.mp g).2.1
  obtain ⟨s,j⟩ := b.target y n
  have w := to_along path j
  rw [s] at w
  obtain ⟨q',e,r'⟩ := b.down_path ok m w (by rw [outer_num];omega)
  rw [outer_num] at e
  obtain rfl := Nat.add_right_cancel e
  apply weak_lift t ok m mo n y
  apply native_cut std g _ (of_along rfl r') res
  intro eq;subst k
  by_cases ne : R5Z.Phys.raw v a = []
  · obtain ⟨d,p⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    rw [R5Z.Phys.raw,p,Option.getD_some] at ne
    have eq := of_not_not (fun h => inside_ne (std_inL std).2.1 p h ne)
    intro π i j y;rw [eq] at y;simp at y
  obtain ⟨d,ds,f⟩ := List.exists_cons_of_ne_nil ne
  have v0 : (parents v a)[0]? = some d.1 := by rw [parents,← R5Z.Phys.raw,f];rfl
  exact first_level (std_inL std).2.1 v0 ((isUpward_iff_parents_D7.mp g).2.2 _ v0).le rfl
end R5ZGraftBT
