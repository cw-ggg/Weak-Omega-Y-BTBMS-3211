import R5ZTreeBTAlong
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

include u

theorem follow_at (m : a ∈ d.colAddrs) :
    segment (z.num 0) (follow x.val.val (loc z a)) = (follow d a).map (Tree.mapCol (inc z)) := by
  obtain ⟨c,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  by_cases n : a.path = []
  · obtain ⟨π,i⟩ := a;change π = [] at n;subst π
    have h := (List.getElem?_eq_some_iff.mp (show d.cols[i]? = _ from t)).1
    have y := rest_segment u.follow_root (i:=i) (by rw [List.length_map,List.length_tail];omega)
    change segment _ (((x.val.val.forestAt z.path).getD .empty).cols.drop (z.col+i+1)) = (d.cols.drop (i+1)).map _
    rw [show z.col+i+1=z.col+1+i by omega,← List.drop_drop]
    rw [← List.map_drop,← List.drop_one,List.drop_drop,Nat.add_comm 1] at y;exact y
  have v : (loc z a).col = a.col := by unfold loc underCol;split <;> simp_all
  have f : follow x.val.val (loc z a) = (follow d a).map (Tree.mapCol (inc z)) := by
    rw [follow,follow,u.deep t n,v]
    rw [Tree.colAt] at t;obtain ⟨F,h,_⟩ := Option.bind_eq_some_iff.mp t
    rw [h,Option.map_some,Option.getD_some,Option.getD_some,ker_map_cols,List.map_drop]
  rw [f];apply complete
  intro b h;obtain ⟨k,g,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp g
  have l : d.colAt (atCol a.path (a.col+1+j)) = some k := by
    rw [follow,List.getElem?_drop] at e
    rw [Tree.colAt];change (d.forestAt a.path).bind _ = _
    cases b : d.forestAt a.path with
    | none => rw [b] at e;simp [Tree.empty,Tree.cols] at e
    | some => rw [b] at e;exact e
  have g := u.high ((Tree.mem_colAddrs_iff _ _).mpr (by rw [l];rfl)) (by simp [ColAddr.num])
  rw [R5Z.Phys.raw,l,Option.getD_some] at g
  cases k with
  | nil => contradiction
  | cons y ys =>
    have a : 1 ≤ y.1 := of_decide_eq_true g
    exact decide_eq_true (show z.num 0 ≤ inc z y.1 by rw [inc,shiftVal,if_pos a];omega)

theorem drop_at (m : a ∈ d.colAddrs) (l : k ≠ 0 ∨ a.num 0 ≠ 0) :
    (R5Z.Phys.raw x.val.val (loc z a)).drop k = Tree.mapCol (inc z) ((R5Z.Phys.raw d a).drop k) := by
  rcases Nat.eq_zero_or_pos (a.num 0) with y|y
  · have h := l.resolve_right (not_not.mpr y)
    rw [zero_addr y,root_loc,R5Z.Phys.raw,R5Z.Phys.raw,u.col,first_root u.block]
    cases k with
    | zero => contradiction
    | succ j => cases j with
      | zero => rfl
      | succ => simp [pair,bare,doubleRoot,lowRoot,Tree.mapCol]
  rw [u.raw_at m y,treeMapCol_eq_map,treeMapCol_eq_map,List.map_drop]

omit u in
theorem clip_le {a b : Column} {ws ts : List Column} (r : ℕ) (l : (Tree.node (a::ws) : Forest) < .node (b::ts)) :
    (Tree.node (a::segment r ws) : Forest) ≤ .node (b::segment r ts) := by
  rw [board_lt] at l;rw [board_le]
  rcases List.cons_lt_cons_iff.mp l with f|⟨f,g⟩
  · exact le_of_lt (List.Lex.rel f)
  obtain rfl := tokens_inj f;exact List.cons_le_cons _ (segment_mono _ g.le)

theorem inner (m : a ∈ d.colAddrs) (v : 0 < a.num 0) (n : k ≤ (parents d a).length)
    (q : ∀ j, (parents d a)[k]? = some j → j < i+1) (r : a.resolve 0 i = some o)
    (path : Chain d a (R5ZBTAdmit.due d a k) (R5ZBTAdmit.start d a k) (i+1)) :
    suffix d a k ≤ shift (i+1) (a.num 0-i) (suffix d o (R5Z.BT.pos (localRow d o) (R5ZBTAdmit.due d a k))) := by
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
  have up : IsUpward x.val.val (loc z a) k (inc z (i+1)) := by
    rw [isUpward_iff_parents_D7,u.ps m v,List.length_map,List.getElem?_map]
    refine ⟨u.at_mem m,n,?_⟩
    intro j g;obtain ⟨b,g1,rfl⟩ := Option.map_eq_some_iff.mp g
    exact inc_mono z (q _ g1)
  have level : InLevel (loc z a) k (inc z (i+1)) := by
    by_cases l : k = 0
    · subst k
      have y := u.high m v
      obtain ⟨t,ts,f⟩ := List.exists_cons_of_ne_nil (show R5Z.Phys.raw d a ≠ [] by intro h;rw [h] at y;contradiction)
      have g : (parents d a)[0]? = some t.1 := by rw [parents,← R5Z.Phys.raw,f];rfl
      exact first_level (std_inL x.val.property).2.1 (q:=inc z t.1)
        (by rw [u.ps m v,List.getElem?_map,g];rfl) ((inc_mono z) (q _ g)).le
    exact fun e => (l e).elim
  have f := native_cut x.val.property up level (u.along m v (.inr (by omega)) path) (u.res r)
  have h := u.lt
  have w : R5Z.BT.pos (localRow d o) (R5ZBTAdmit.due d a k) ≠ 0 ∨ o.num 0 ≠ 0 := by
    by_cases b : o.num 0 = 0
    · left
      have ne : k ≠ 0 := by
        intro e;subst k
        have y := u.high m v
        obtain ⟨t,ts,f⟩ := List.exists_cons_of_ne_nil (show R5Z.Phys.raw d a ≠ [] by intro h;rw [h] at y;contradiction)
        have g : (parents d a)[0]? = some t.1 := by rw [parents,← R5Z.Phys.raw,f];rfl
        have gg := q _ g
        rw [f] at y;have m : 1 ≤ t.1 := of_decide_eq_true y
        have := ColAddr.resolve_num r;omega
      have y := query_nonempty (E:=x.val.val) (c:=loc z a) (k:=k) (by omega) (by rw [u.ps m v,List.length_map];exact n)
      rw [u.query_at m k] at y
      rw [zero_addr b,localRow,R5Z.Phys.raw,first_root u.block];exact cursor_pair (fun g => y (by rw [g];rfl))
    exact .inr b
  rw [u.query_at m k,u.cursor_at mo,suffix,suffix,ker_shift_node,List.map_cons] at f
  have e := clip_le (z.num 0) f
  have r1 : z.num 0 ≤ inc z (i+1) := by rw [inc,shiftVal,if_pos (by omega)];omega
  rw [shift_segment _ _ _ r1,u.follow_at m,u.follow_at mo,u.drop_at m (.inr v.ne'),u.drop_at mo w] at e
  have y : (loc z a).num 0-inc z (i+1) = a.num 0-i := by rw [loc,num,inc,shiftVal,if_pos (by omega)];omega
  rw [y,← List.map_cons,← List.map_cons,← List.map_cons] at e
  rw [← ker_shift_node,← ker_shift_node,← ker_shift_node] at e
  change shift 1 (z.num 0-1) (suffix d a k) ≤ shift (inc z (i+1)) (a.num 0-i)
    (shift 1 (z.num 0-1) (suffix d o (R5Z.BT.pos (localRow d o) (R5ZBTAdmit.due d a k)))) at e
  have eq (F : Forest) : shift (inc z (i+1)) (a.num 0-i) (shift 1 (z.num 0-1) F) =
      shift 1 (z.num 0-1) (shift (i+1) (a.num 0-i) F) := by
    unfold inc shift;rw [treeMap_map,treeMap_map];congr 1
    funext b;simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
  rw [eq] at e
  exact le_of_not_gt fun f => e.not_gt ((shift_lt_shift _ _).mpr f)
end Site
end R5ZTreeBT
