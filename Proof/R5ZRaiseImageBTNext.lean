import R5ZRaiseImageBTSiblings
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
variable {ls : List Forest} {l : Layer} {e : Forest}

theorem first_suffix (m : Head E c p) : suffix E c 0 = localSuffix E c := by
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents m))
  obtain ⟨D,t,k⟩ := Option.bind_eq_some_iff.mp h
  rw [suffix,localSuffix,follow,R5Z.Phys.raw,h,t,Option.getD_some,Option.getD_some,List.drop_zero,
    List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp k).1,(List.getElem?_eq_some_iff.mp k).2]

theorem high_rem (u : DoubleBlock d) (z : 0 < r) (m : C ∈ (rem r d).cols) :
    ∃ q, C.head?.map Prod.fst = some q ∧ r ≤ q := by
  have t := R5ZTreeBT.high_shift (Nat.sub_lt z (by decide : 0 < 1)) u C m
  rw [Nat.sub_add_cancel z] at t
  cases C with
  | nil => contradiction
  | cons x xs => exact ⟨_,rfl,of_decide_eq_true t⟩

theorem next_start (lt : p < c.num 0) (u : R5ZGraftBT.Prepared ⟨d::ls,Y⟩) (ex : Exit p cs)
    (t : (localSuffix E c).cols = branch (c.num 0) p d ++ (putLayer (c.num 0+d.cols.length) p ⟨ls,Y⟩ ++ cs))
    (ok : Cover E c (branch (c.num 0) p d)) (h : Head E (past c d.cols.length) p) :
    Start E (past c d.cols.length) p := by
  have g := (u.2.2 _ (.head _)).1
  have len : (branch (c.num 0) p d).length = d.cols.length := branch_len g _ _
  have pos : 0 < d.cols.length := R5ZTreeBT.pos g
  have anchor : Head E c p := by rw [Head,parents,drop_col t];rfl
  have r : (past c d.cols.length).resolve 0 (c.num 0) = some c := by
    have y := same_resolve c.path (show c.col < c.col+d.cols.length by omega);exact y
  have j : Lead E (past c d.cols.length) (c.num 0) := by
    rcases (show 1 ≤ d.cols.length from pos).eq_or_lt with e|l
    · rw [show d.cols.length = 1 by omega];have q := R5ZRenameBTFull.direct (E:=E) (past c 1)
      rw [past_num,Nat.add_sub_cancel] at q;exact q
    apply (R5ZRenameBTFull.band_lead (r:=c.num 0+1) (by rw [past_num];omega) _ (by omega)).1
    intro i a b
    rw [past_num] at b
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    have n : k+1 < (branch (c.num 0) p d).length := by omega
    have eq : E.colAt (past c (k+1)) = some (branch (c.num 0) p d)[k+1] :=
      past_slot (by rw [t,List.getElem?_append_left n,List.getElem?_eq_getElem n])
    obtain ⟨q,x,y⟩ := high_rem g (by omega : 0 < c.num 0)
      (show (branch (c.num 0) p d)[k+1] ∈ (rem (c.num 0) d).cols from List.getElem_mem (l:= (rem (c.num 0) d).cols) (n:=k) (by simpa [branch] using n))
    have a : Head E (past c (k+1)) q := by
      rw [Head,parents,eq,Option.getD_some,List.getElem?_map,← List.head?_eq_getElem?];exact x
    rw [show c.num 0+1+k = (past c (k+1)).num 0 by rw [past_num];omega]
    refine ⟨_,_,same_resolve _ (by omega : c.col+(k+1)<c.col+d.cols.length),a,?_,by omega⟩
    have rule := ok (outer (k+1)) (col_mem (show (Tree.node (branch (c.num 0) p d) : Forest).colAt (outer (k+1)) = _ from List.getElem?_eq_getElem n))
    rw [Head,parents,eq,Option.getD_some,List.getElem?_map] at a
    obtain ⟨⟨q,H⟩,f,rfl⟩ := Option.map_eq_some_iff.mp a
    exact rule.vis 0 q H (by rw [Tree.entryAt,eq];exact f)
  refine ⟨j.path.tail (base_step r anchor),?_⟩
  intro ve i w path res hi
  rcases j.split _ _ path res with v|v
  · rcases v.cases_head with he|⟨q,⟨o,e,hq⟩,y⟩
    · subst i;have eq := Option.some.inj (res.symm.trans r);subst w
      rw [Ticket,first_suffix h,cursorAt,query,cutQuery_zero,R5Z.BT.pos,cursor_nil_right,first_suffix anchor,
        localSuffix,localSuffix,ker_shift_node,board_lt]
      change board (localSuffix E (past c d.cols.length)).cols < board (((localSuffix E c).cols).map _)
      rw [past_cols,t,← len,List.drop_left,len,past_num,Nat.add_sub_cancel_left]
      exact siblings lt le_rfl ex u
    obtain rfl := Option.some.inj (e.symm.trans r)
    rw [Scan.resp_eq_parents,cursor_nil_right,anchor] at hq
    obtain rfl := Option.some.inj hq;exact (hi.not_ge (path_le ve y)).elim
  obtain ⟨a,y,z⟩ := v;exact high_ticket h ⟨a,y,lt.trans_le z⟩ _
end R5ZRaiseImageBT
