import R5ZRaiseImageBTWalk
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
namespace Child
variable (h : Child E c p d A ds)
include h

theorem drop_eq (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (r : b.resolve 0 i = some o)
    (k0 : k = 0 → 0 < i) (len : k ≤ (parents E (underCol c b)).length) :
    (R5Z.Phys.raw E (underCol c o)).drop (cursorAt E (underCol c b) (underCol c o) k) =
    (R5Z.Phys.raw (adjoin A d) (spot A o)).drop (cursorAt (adjoin A d) (spot A b) (spot A o) k) := by
  rw [cursorAt,cursorAt,h.ask m n]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
    have eq : underCol c (outer 0) = c := by cases c;simp [underCol]
    have ne := query_nonempty (Nat.pos_of_ne_zero (fun a => (lt_irrefl _ (k0 a)))) len
    rw [h.ask m n] at ne
    rw [eq,first_spot,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,h.start,first_col h.supplied.1]
    obtain ⟨x,xs,y⟩ := List.exists_cons_of_ne_nil ne;rw [y]
    change (pair p).drop (cursor [Tree.empty,Tree.empty] (x::xs)) =
      doubleRoot.drop (cursor [Tree.empty,Tree.empty] (x::xs))
    have lo : (Tree.empty : Key) ≤ x := by
      obtain ⟨cs⟩ := x
      cases cs with
      | nil => exact le_rfl
      | cons => exact le_of_lt (by rfl)
    rw [cursor];rcases lo.eq_or_lt with rfl|l
    · rw [if_neg (lt_irrefl _),if_pos rfl];rfl
    rw [if_pos l];rfl
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
  rw [R5Z.Phys.row,R5Z.Phys.row,h.num_eq,R5Z.Phys.raw,R5Z.Phys.raw,h.col mo (by rw [ColAddr.resolve_num r];exact hi)]

theorem high_follow (j : ℕ) : ∀ C ∈ follow (adjoin A d) (spot A (outer j)), stays (p+1) C = true := by
  have t := R5ZTreeBT.high_shift (h.lt.trans_eq h.size) h.supplied.1
  obtain ⟨cs,k⟩ := h.supplied.1.start
  rw [ker_shift_node,Tree.cols,k,List.tail_cons] at t
  change ∀ C ∈ (A.cols ++ (shift 1 (A.cols.length-1) d).cols).drop (A.cols.length+j+1), _
  rw [← R5ZPaste.node_cols d,k,ker_shift_node,Tree.cols,List.map_cons,Nat.add_assoc,← List.drop_drop,
      List.drop_left,List.drop_succ_cons]
  exact fun _ m => t _ (List.drop_subset _ _ m)

theorem inner_ticket (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (ve : CondV E) (hp : 0 < q)
    (up : IsUpward E (underCol c b) k q) (path : Along E (underCol c b) k q)
    (res : (underCol c b).resolve 0 q = some w) : Ticket E (underCol c b) w k q := by
  obtain ⟨i,o,r,rfl,rfl,h0,t⟩ := h.move_cut m n ve hp up path res
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
  rw [Ticket,suffix,suffix,h.drop_eq m n r h0 (isUpward_iff_parents_D7.mp up).2.1,h.num_eq,
    R5Z.Phys.raw,h.col m n,h.follow_eq m,h.follow_eq mo,ker_shift_node,List.map_cons,List.map_append,board_lt]
  rw [Ticket,suffix,suffix,ker_shift_node,List.map_cons,board_lt] at t
  rcases List.cons_lt_cons_iff.mp t with j|⟨j,g⟩
  · exact List.Lex.rel j
  rw [← R5Z.Phys.raw,tokens_inj j];apply List.Lex.cons
  apply R5ZTreeBT.stable_lt g
  intro C k D ts eq
  split at eq
  case isFalse => contradiction
  next a =>
    obtain ⟨π,jj⟩ := b;change π = [] at a;subst π
    have t : i < jj := by simpa [ColAddr.num] using ColAddr.resolve_lt r
    obtain rfl := Option.some.inj (r.symm.trans (outer_resolve t))
    obtain ⟨C,m,rfl⟩ := List.mem_map.mp k
    have u := h.high_follow i _ m
    have v := h.exit;rw [eq] at v
    cases C with
    | nil => contradiction
    | cons x xs =>
      have lt : p+1 ≤ x.1 := of_decide_eq_true u
      rw [treeMapCol_eq_map,List.map_cons]
      cases D with
      | nil => exact List.Lex.nil
      | cons y ys =>
        have l := v y.1 rfl
        exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (show y.1 < shiftVal (A.cols.length+i) _ x.1 by unfold shiftVal;split <;> omega)))
end Child
end R5ZRaiseImageBT
