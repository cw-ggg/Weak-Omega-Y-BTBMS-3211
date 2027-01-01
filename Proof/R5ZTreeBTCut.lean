import R5ZTreeBTPay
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

/- 取 R5ZBTMaterial.kernel_ok 的单个实际切口，保留弱后缀界。 -/
theorem kernel_at {c : ColAddr} (h : InL A) (up : IsUpward A c k q) (l : InL (litCap A c k q))
    (path : Along A c k q)
    (order : ∀ {o}, c.resolve 0 q = some o → suffix A c k ≤ shift q (c.num 0-q)
      (suffix A o (R5Z.BT.pos (R5Z.Phys.row A o) (query A c k)))) :
    Success (litCap A c k q) (localSuffix A c) := by
  have hs := stopData_litCap up
  have u := litCap_ordinary h.2.1 up l.1 l.2.1
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary u)
  have kd := ker_kernelDefined l hs hr
  refine ⟨_,_,hs,hr,kd,?_⟩
  obtain ⟨ro,_,idx,_⟩ := rootData_spec hs hr
  have len := congrArg List.length (word_kernel l.1 hs hr kd (localSuffix A c))
  rw [List.length_append,List.length_map] at len
  have strict := (Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil (kerPrefix_ne_nil _ _ _))).trans_eq len.symm
  change mu (localSuffix A c) < mu _ at strict
  have un : localSuffix A c = diamond ((R5Z.Phys.raw A c).take k) (suffix A c k) := by
    obtain ⟨F,col,hF,hc',he,_⟩ := localSuffix_spec_G6 (isUpward_iff_parents_D7.mp up).1
    simp only [he,R5Z.Phys.raw,suffix,follow,hc',hF,Option.getD_some,diamond,List.take_append_drop]
  rw [filling_identity l.1 hs hr,context_litCap_localSuffix up hs] at strict ⊢
  conv_lhs at strict => rw [un]
  conv_lhs => rw [un]
  let n := capPos A c 0 + mu (localSuffix A c)
  let T := shift q (c.num 0-q) (rootTail (safePrefix A n) rd rd.cursor)
  have nt : T.cols ≠ [] := by unfold T;rw [shift,ker_map_cols];simp [rootTail,Tree.cols]
  have cut : suffix A c k ≤ shift q (c.num 0-q) (rootTail A rd rd.cursor) := by
    rw [rootTail,idx,cap_cursor h up path hr kd]
    exact order ro
  apply (diamond_lt_diamond_iff_G7 _ (X:=suffix A c k) (X':=T) (List.cons_ne_nil _ _) nt).mpr
  apply clip_lt (Q:=(R5Z.Phys.raw A c).take k) cut (List.cons_ne_nil _ _) nt _ strict
  rcases clip_root A rd idx n rd.cursor with t|⟨i,t⟩
  · left;unfold T;rw [t];rfl
  right;refine ⟨i,?_⟩;unfold T;rw [t,shift,shift,sp_map]

theorem shifted (m : a ∈ d.colAddrs) (A : Forest) (k : ℕ) :
    suffix (adjoin A d) (spot A a) k = shift 1 (off A) (suffix d a k) := by
  have g := after_spot A m
  rw [after,after,ker_shift_node] at g
  rw [suffix,spot_raw,treeMapCol_eq_map,← List.map_drop,← treeMapCol_eq_map,suffix,ker_shift_node,
    List.map_cons,Tree.node.inj g]

include u

theorem pos_cut (b : Strong y.val.val) (up : Up y.val.val d a k (i+1))
    (v : InL (hat y.val.val d a k (i+1)))
    (path : Along (adjoin y.val.val d) (spot y.val.val a) k (ren y.val.val (i+1)))
    (ch : Chain d a (R5ZBTAdmit.due d a k) (R5ZBTAdmit.start d a k) (i+1)) :
    Predict y.val.val d a k (i+1) := by
  apply kernel_at (u.legal b) up v path
  intro o res
  have h := R5ZBTAdmit.positive b
  have lt := ColAddr.resolve_lt res
  rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
  obtain ⟨o',e⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (res.symm.trans (by rw [ren_pos h];exact spot_resolve _ e))
  obtain ⟨m,n,g⟩ := isUpward_iff_parents_D7.mp up
  rw [spot_mem] at m
  rw [spot_parents,List.length_map] at n
  have l := u.inner m (by omega) n (fun j r => (ren_ord _).lt_iff_lt.mp (g _
    (by rw [spot_parents,List.getElem?_map,r];rfl))) e ch
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp e).1
  let B := y.val.val
  have eq (G : Forest) : shift (ren B (i+1)) ((spot B a).num 0-ren B (i+1)) (shift 1 (off B) G) =
      shift 1 (off B) (shift (i+1) (a.num 0-i) G) := by
    rw [pos_num h,show ren B (i+1) = i+1+off B from rfl,shift,shift,shift,shift,treeMap_map,treeMap_map]
    congr 1;funext n;simp only [B,shiftVal,Function.comp_apply];split_ifs <;> omega
  rw [R5Z.BT.pos,spot_keys h,spot_query h,changeQ,changeQ,cursor_map (kappa_strictMono _ _ _),shifted m,
    shifted mo,eq]
  exact shift_le_shift_D3 _ _ l

theorem at_site (s : Strong x.val.val) (b : Strong y.val.val) (l : x.val.val < y.val.val)
    (up : IsUpward (adjoin y.val.val d) (spot y.val.val a) k q)
    (v : InL (litCap (adjoin y.val.val d) (spot y.val.val a) k q)) (nz : a.num 0 = 0 → k ≠ 0) :
    Success (litCap (adjoin y.val.val d) (spot y.val.val a) k q) (R5ZBTAdmit.tail y.val.val d a) := by
  have ok := u.legal b
  have path := R5ZBTAdmit.cap_path ok up v
  obtain ⟨j,rfl,ch⟩ := lower_along (R5ZBTAdmit.positive b) ok.1 nz path
  cases j with
  | zero => exact u.zero_cut s b l up v ch
  | succ => exact u.pos_cut b up v path ch
end Site
end R5ZTreeBT
