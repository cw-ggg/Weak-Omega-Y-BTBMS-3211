import R5ZTreeBTValid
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

abbrev liftQ (z : ColAddr) (W : List Key) := W.map (kappa 1 (z.num 0-1) 1)
include u

theorem ps (m : a ∈ d.colAddrs) (v : 0 < a.num 0) :
    parents x.val.val (loc z a) = (parents d a).map (inc z) := by
  rw [parents,← R5Z.Phys.raw,u.raw_at m v,treeMapCol_eq_map,List.map_map,parents,List.map_map];rfl

theorem keys_at (m : a ∈ d.colAddrs) :
    keys (R5Z.Phys.row x.val.val (loc z a)) = liftQ z (keys (localRow d a)) := by
  rcases Nat.eq_zero_or_pos (a.num 0) with f|v
  · rw [zero_addr f,root_loc,R5Z.Phys.row,localRow,R5Z.Phys.raw,R5Z.Phys.raw,u.col,first_root u.block];rfl
  rw [R5Z.Phys.row,u.raw_at m v,u.num_eq,inc,shiftVal,if_pos (by omega)]
  simp only [liftQ,localRow,keys,priceRow,treeMapCol_eq_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simpa only [one_mul,shift,inc] using relKey_shift 1 (z.num 0-1) 1 (a.num 0+1) (by omega) e.2

theorem query_at (m : a ∈ d.colAddrs) (k : ℕ) :
    query x.val.val (loc z a) k = liftQ z (R5ZBTAdmit.due d a k) := by
  rw [query,R5ZBTAdmit.due,cutQuery,cutQuery,u.keys_at m,liftQ,liftQ,← List.map_take,nu_map (kappa_strictMono _ _ _)]

theorem cursor_at (m : o ∈ d.colAddrs) (W : List Key) :
    R5Z.BT.pos (R5Z.Phys.row x.val.val (loc z o)) (liftQ z W) = R5Z.BT.pos (localRow d o) W := by
  rw [R5Z.BT.pos,u.keys_at m,liftQ,liftQ,cursor_map (kappa_strictMono _ _ _)];rfl

omit u in
theorem cursor_pair (h : W ≠ []) : cursor [Tree.empty,Tree.empty] W ≠ 0 := by
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil h
  have l : Tree.empty ≤ a := by
    cases a with
    | node cs => cases cs with
      | nil => exact le_rfl
      | cons => exact le_of_lt (by rfl)
  rcases l.eq_or_lt with rfl|l <;> simp [cursor, *]

theorem dropped (m : o ∈ d.colAddrs) (e : o.num 0 = 0 → W ≠ []) :
    (R5Z.Phys.raw x.val.val (loc z o)).drop (R5Z.BT.pos (localRow d o) W) =
      Tree.mapCol (inc z) ((R5Z.Phys.raw d o).drop (R5Z.BT.pos (localRow d o) W)) := by
  rcases Nat.eq_zero_or_pos (o.num 0) with h|v
  · have a := cursor_pair (e h)
    rw [zero_addr h,root_loc,localRow,R5Z.Phys.raw,R5Z.Phys.raw,u.col,first_root u.block]
    change (pair p).drop (cursor [Tree.empty,Tree.empty] W) =
      Tree.mapCol (inc z) (doubleRoot.drop (cursor [Tree.empty,Tree.empty] W))
    cases t : cursor [Tree.empty,Tree.empty] W with
    | zero => exact (a t).elim
    | succ i => cases i with
      | zero => rfl
      | succ => simp [pair,bare,doubleRoot,lowRoot,Tree.mapCol]
  rw [u.raw_at m v,treeMapCol_eq_map,treeMapCol_eq_map,List.map_drop]

theorem response (m : o ∈ d.colAddrs) (e : o.num 0 = 0 → W ≠ []) :
    g (R5Z.Phys.row x.val.val (loc z o)) (liftQ z W) = (g (localRow d o) W).map (inc z) := by
  rw [read_g,u.cursor_at m,parents,← R5Z.Phys.raw,List.getElem?_map,← List.head?_drop,u.dropped m e,
    treeMapCol_eq_map,List.head?_map,Option.map_map]
  simp only [g,rest,List.head?_drop,localRow,priceRow,List.getElem?_map,Option.map_map];rfl

theorem res (r : a.resolve 0 i = some o) : (loc z a).resolve 0 (inc z (i+1)) = some (loc z o) := by
  have := u.lt
  rw [inc,shiftVal,if_pos (by omega),show i+1+(z.num 0-1)=i+z.num 0 by omega];exact resolve z r

theorem up_path (m : a ∈ d.colAddrs) (l : W ≠ [] ∨ q ≠ 0) (t : Chain d a W i q) :
    GPath x.val.val (loc z a) (liftQ z W) (inc z i) (inc z q) := by
  induction t with
  | refl => exact .refl
  | @tail j q _ e ih =>
    obtain ⟨b,o,rfl,g,f⟩ := e
    have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp g).1
    have k (z : o.num 0 = 0) : W ≠ [] := by
      rcases l with h|h
      · exact h
      rw [zero_addr z,localRow,R5Z.Phys.raw,first_root u.block,R5Z.BT.g,rest,List.head?_drop] at f
      intro y;subst W
      simp only [R5Z.BT.pos,cursor_nil_right] at f
      exact h (Option.some.inj f).symm
    apply (ih (.inr (by omega))).tail
    exact (read_edge _ _ _ _ _).mpr ⟨_,u.res g,by rw [u.response mo k,f];rfl⟩

theorem down_path (m : a ∈ d.colAddrs) (l : W ≠ [] ∨ z.num 0 ≤ r)
    (t : GPath x.val.val (loc z a) (liftQ z W) (inc z i) r) :
    ∃ q, r = inc z q ∧ Chain d a W i q := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | @tail j q _ e ih =>
    have lt := edge_lt (std_inL x.val.property).1 e
    obtain ⟨b,rfl,g⟩ := ih (l.imp_right fun h => h.trans lt.le)
    cases b with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ b =>
      obtain ⟨o,f,h⟩ := (read_edge _ _ _ _ _).mp e
      have v := ColAddr.resolve_lt f
      rw [u.num_eq,(inc_mono z).lt_iff_lt] at v
      obtain ⟨o',r'⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a b).mpr ⟨by omega,by omega⟩)
      obtain rfl := Option.some.inj (f.symm.trans (u.res r'))
      have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r').1
      have k (t : o'.num 0 = 0) : W ≠ [] := by
        rcases l with y|y
        · exact y
        have e := ColAddr.resolve_num r'
        have := u.lt
        rw [inc,shiftVal,if_pos (by omega)] at lt;omega
      rw [u.response mo k] at h
      obtain ⟨w,h1,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_,rfl,g.tail ⟨_,_,rfl,r',h1⟩⟩

theorem start_at (m : a ∈ d.colAddrs) (v : 0 < a.num 0) (k : ℕ) :
    cutStart x.val.val (loc z a) k = inc z (R5ZBTAdmit.start d a k) := by
  rw [cutStart,R5ZBTAdmit.start,u.ps m v,List.getElem?_map];split
  · have := u.lt;rw [u.num_eq];unfold inc shiftVal;split_ifs <;> omega
  cases (parents d a)[k-1]? <;> rfl

theorem along (m : a ∈ d.colAddrs) (v : 0 < a.num 0) (l : R5ZBTAdmit.due d a k ≠ [] ∨ q ≠ 0)
    (t : Chain d a (R5ZBTAdmit.due d a k) (R5ZBTAdmit.start d a k) q) :
    Along x.val.val (loc z a) k (inc z q) := by
  apply of_along (u.query_at m _);rw [u.start_at m v];exact u.up_path m l t
end Site
end R5ZTreeBT
