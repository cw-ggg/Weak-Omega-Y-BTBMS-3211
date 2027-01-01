import R5ZRaiseImageBTPay
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZBTAdmit (spot ren off Present spot_col spot_resolve spot_mem spot_eq first_col first_spot)
open R5ZTreeBT (rem width)
open R5ZRenameBTFull (next_cols past_cols past_slot drop_col)
open R5WReselectReview (Cut)
variable {A d D : Forest} {x : Cut} {b u0 : ColAddr} {C : Column}

theorem branch_mem (u : DoubleBlock d) (r p : ℕ) (m : b ∈ (Tree.node (branch r p d) : Forest).colAddrs) : b ∈ d.colAddrs := by
  obtain ⟨cs,k⟩ := u.start
  rw [Tree.mem_colAddrs_iff,branch,rem,ker_shift_node,Tree.cols,k,List.tail_cons] at m
  rw [Tree.mem_colAddrs_iff,← R5ZPaste.node_cols d,k]
  obtain ⟨π,i⟩ := b
  cases π with
  | nil =>
    change ((pair p :: cs.map _)[i]?).isSome at m
    change ((doubleRoot :: cs)[i]?).isSome
    simpa using m
  | cons x π =>
    obtain ⟨j,l⟩ := x
    rw [colAt_node_cons] at m ⊢
    cases j with
    | zero =>
      obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp m
      rw [List.getElem?_cons_zero,Option.bind_some] at t
      obtain ⟨y,a,e⟩ := Option.bind_eq_some_iff.mp t
      have g := List.mem_of_getElem? a;simp [pair,bare,lowRoot] at g
      rcases g with rfl|rfl <;> rw [spx_colAt_empty] at e <;> contradiction
    | succ j =>
      rw [List.getElem?_cons_succ,List.getElem?_map] at m
      rw [List.getElem?_cons_succ]
      obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp m
      obtain ⟨_,a,f⟩ := Option.bind_eq_some_iff.mp t
      obtain ⟨_,a,y⟩ := Option.bind_eq_some_iff.mp a
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp a
      rw [treeMapCol_eq_map,List.getElem?_map] at y
      obtain ⟨e,z,rfl⟩ := Option.map_eq_some_iff.mp y
      rw [x,Option.bind_some,z,Option.bind_some]
      change (Tree.map _ e.2).colAt _ = some _ at f
      rw [Tree.colAt,ker_forestAt_map] at f
      obtain ⟨_,a,v⟩ := Option.bind_eq_some_iff.mp f
      obtain ⟨_,az,rfl⟩ := Option.map_eq_some_iff.mp a
      rw [ker_map_cols,List.getElem?_map] at v
      rw [Tree.colAt,az,Option.bind_some]
      exact Option.isSome_iff_exists.mpr ((Option.map_eq_some_iff.mp v).imp fun _ t => t.1)

theorem branch_cover (root : E.colAt (outer 0) = some []) (head : follow E (outer 1) = (rem 1 D).cols)
    (u : DoubleBlock D) (v : Supplied d) (lt : d < D) (l : Live s p) (pos : 0 < p)
    (k : p < c.num 0) (act : Active E c s) (start : Start E c p)
    (t : (localSuffix E c).cols = branch (c.num 0) p d ++ ds) (ex : Exit (p+1) ds) :
    Cover E c (branch (c.num 0) p d) := by
  obtain ⟨x,e,a,_⟩ := finite_rank (c.num 0-2)
  have h : Child E c p d x.val.val ds := by
    refine ⟨v,⟨x,rfl,a.1⟩,?_,k,t,ex,root⟩
    rw [← e,R5ZFan.finite,Tree.cols,List.length_cons,List.length_replicate];omega
  intro b m
  rcases Nat.eq_zero_or_pos (b.num 0) with y|y
  · rw [R5ZBTAdmit.zero_addr y,show underCol c (outer 0) = c by cases c;simp [underCol]]
    apply at_pair h.start l pos k act start
    apply pay_rem h.start act.anchor head u v.1 (by omega) _ ex k lt
    exact R5ZRenameBTFull.next_cols t
  exact h.inside (branch_mem v.1 _ _ m) y
end R5ZRaiseImageBT
