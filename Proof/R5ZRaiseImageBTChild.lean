import R5ZRaiseImageBTWeak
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

abbrev branch (r p : ℕ) (d : Forest) := pair p :: (rem r d).cols

theorem branch_len (h : DoubleBlock d) (r p : ℕ) : (branch r p d).length = width d :=
  R5ZGraftBT.chunk_len h r

structure Child (E : Forest) (c : ColAddr) (p : ℕ) (d A : Forest) (ds : List Column) : Prop where
  supplied : Supplied d
  prefixOK : ∃ x : Cut, A = x.val.val ∧ Strong x.val.val
  size : c.num 0 = A.cols.length
  lt : p < c.num 0
  table : (localSuffix E c).cols = branch (c.num 0) p d ++ ds
  exit : Exit (p+1) ds
  root : E.colAt (outer 0) = some []

namespace Child
variable (h : Child E c p d A ds)
include h

theorem pos : Present A := by rw [Present,← h.size];exact (Nat.zero_le _).trans_lt h.lt

theorem law : InL (adjoin A d) := by
  obtain ⟨x,e,s⟩ := h.prefixOK;rw [e];exact R5ZBTAdmit.valid s h.supplied

theorem num_eq (b : ColAddr) : (underCol c b).num 0 = (spot A b).num 0 := by
  rw [spot,num,num,outer_num,h.size]

theorem start : E.colAt c = some (pair p) := drop_col h.table

theorem cols {i : ℕ} (t : d.cols[i]? = some C) (n : 0 < i) :
    E.colAt (past c i) = some (Tree.mapCol (ren A) C) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n.ne'
  have k : d.cols.tail[i]? = some C := by rw [List.getElem?_tail];exact t
  have l := (List.getElem?_eq_some_iff.mp k).1
  apply past_slot
  rw [h.table,branch,List.cons_append,List.getElem?_cons_succ,rem,ker_shift_node,Tree.cols,
    List.getElem?_append_left (by rw [List.length_map];exact l),List.getElem?_map,k,h.size];rfl

theorem deep (m : b ∈ d.colAddrs) (ne : b.path ≠ []) :
    E.forestAt (underCol c b).path = (d.forestAt b.path).map (shift 1 (off A)) := by
  obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  obtain ⟨π,k⟩ := b
  cases π with
  | nil => contradiction
  | cons u π =>
    obtain ⟨i,j⟩ := u
    rw [Tree.colAt,ker_forestAt_cons] at t
    obtain ⟨F,y,slot⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨e,g,s⟩ := Option.bind_eq_some_iff.mp y
    obtain ⟨D,t,v⟩ := Option.bind_eq_some_iff.mp g
    have n : 0 < i := by
      by_contra! a;obtain rfl := Nat.eq_zero_of_le_zero a
      obtain ⟨cs,q⟩ := h.supplied.1.start
      rw [q,List.getElem?_cons_zero] at t;obtain rfl := Option.some.inj t
      have r := List.mem_of_getElem? v;simp [doubleRoot,lowRoot] at r;subst e
      have bad : (Tree.empty : Forest).colAt ⟨π,k⟩ = some _ := Option.bind_eq_some_iff.mpr ⟨_,s,slot⟩
      rw [spx_colAt_empty] at bad;contradiction
    have r := h.cols t n
    rw [Tree.colAt] at r
    obtain ⟨G,l,f⟩ := Option.bind_eq_some_iff.mp r
    change E.forestAt c.path = some G at l
    change G.cols[c.col+i]? = _ at f
    rw [underCol,Tree.forestAt_append,ker_forestAt_cons,g]
    change (E.forestAt c.path).bind _ = _
    rw [l,Option.bind_some,ker_forestAt_cons,f,Option.bind_some,treeMapCol_eq_map,
      List.getElem?_map,v,Option.map_some,Option.bind_some,Option.bind_some]
    exact ker_forestAt_map _ _ _

theorem col (m : b ∈ d.colAddrs) (n : 0 < b.num 0) :
    E.colAt (underCol c b) = (adjoin A d).colAt (spot A b) := by
  rw [spot_col]
  by_cases ne : b.path = []
  · obtain ⟨π,i⟩ := b;change π = [] at ne;subst π
    obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    rw [t];exact h.cols t (by simpa [ColAddr.num] using n)
  rw [Tree.colAt,h.deep m ne,Tree.colAt]
  cases d.forestAt b.path <;> simp [shift,ker_map_cols,ren]
  obtain ⟨π,i⟩ := b;cases π with
  | nil => contradiction
  | cons x π => cases x;rfl

theorem follow_eq (m : b ∈ d.colAddrs) : follow E (underCol c b) =
    follow (adjoin A d) (spot A b) ++ (if b.path = [] then ds else []) := by
  have af := R5ZBTAdmit.after_spot A m
  rw [after,after,ker_shift_node] at af
  rw [Tree.node.inj af]
  by_cases ne : b.path = []
  · rw [if_pos ne]
    obtain ⟨π,i⟩ := b;change π = [] at ne;subst π
    have k := h.table
    have len : i+1 ≤ (branch (c.num 0) p d).length := by
      rw [branch_len h.supplied.1];exact (List.getElem?_eq_some_iff.mp
        (show ∃ C, d.cols[i]? = some C from Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)).choose_spec).1
    rw [show follow E (underCol c ⟨[],i⟩) = (localSuffix E c).cols.drop (i+1) by rw [follow,localSuffix,Tree.cols,List.drop_drop,← Nat.add_assoc];rfl]
    rw [k,List.drop_append_of_le_length len,branch,List.drop_succ_cons,rem,ker_shift_node,Tree.cols,
      ← List.map_drop,h.size]
    change _ = (d.cols.drop (i+1)).map _ ++ ds
    rw [← List.drop_one,List.drop_drop,Nat.add_comm 1]
  rw [if_neg ne,List.append_nil,follow,h.deep m ne,follow]
  obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  obtain ⟨_,k,_⟩ := Option.bind_eq_some_iff.mp t
  rw [k,Option.map_some,Option.getD_some,Option.getD_some,shift,ker_map_cols,← List.map_drop]
  obtain ⟨π,i⟩ := b;cases π with
  | nil => contradiction
  | cons x π => cases x;rfl
end Child
end R5ZRaiseImageBT
