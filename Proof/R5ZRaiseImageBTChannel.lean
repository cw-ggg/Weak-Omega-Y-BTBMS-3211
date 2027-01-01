import R5ZRaiseImageBTChild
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
open R5ZBTAdmit (Chain changeQ ren_pos zero_addr localRow spot_g)
namespace Child
variable (h : Child E c p d A ds)
include h


theorem up_resolve (t : b.resolve 0 i = some o) : (underCol c b).resolve 0 (A.cols.length+i) = some (underCol c o) := by
  rw [← h.size,Nat.add_comm];exact resolve c t

theorem head (m : b ∈ d.colAddrs) (n : 0 < b.num 0) :
    ∃ q, Head (adjoin A d) (spot A b) q ∧ A.cols.length ≤ q := by
  obtain ⟨x,e,s⟩ := h.prefixOK;rw [e]
  exact R5ZGraftBT.spot_high s h.supplied n.ne' m

theorem ps (m : b ∈ d.colAddrs) (n : 0 < b.num 0) :
    parents E (underCol c b) = parents (adjoin A d) (spot A b) := by rw [parents,parents,h.col m n]

theorem ask (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (k : ℕ) :
    query E (underCol c b) k = query (adjoin A d) (spot A b) k := by
  rw [query,query,R5Z.Phys.row,R5Z.Phys.row,h.num_eq,R5Z.Phys.raw,R5Z.Phys.raw,h.col m n]

theorem cut (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (k : ℕ) :
    cutStart E (underCol c b) k = cutStart (adjoin A d) (spot A b) k := by
  rw [cutStart,cutStart,h.num_eq,h.ps m n]

variable {W : List Key}

theorem edge (m : b ∈ d.colAddrs) (r : b.resolve 0 i = some o) (a : W ≠ [] ∨ 0 < i) :
    Edge E (actualKeys E) (underCol c b) (W.map (↑)) (A.cols.length+i) q ↔
    Edge (adjoin A d) (actualKeys (adjoin A d)) (spot A b) (W.map (↑)) (A.cols.length+i) q := by
  rw [read_edge,read_edge]
  simp only [h.up_resolve r,spot_resolve A r,Option.some.injEq,exists_eq_left']
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
    have ne := a.resolve_right (lt_irrefl _)
    have eq : underCol c (outer 0) = c := by cases c;simp [underCol]
    rw [eq,first_spot]
    constructor
    · intro y
      obtain ⟨rfl,rfl⟩ := zero_send ne h.start y
      rw [read_g,parents,R5Z.Phys.row,R5Z.Phys.raw,first_col h.supplied.1]
      change [0,0][cursor [Tree.empty,Tree.empty] unitQ]? = some (0 : ℕ);simp [unitQ,cursor,cursor_nil_right]
    intro y
    obtain ⟨rfl,rfl⟩ := zero_send ne (show (adjoin A d).colAt _ = some (pair 0) from first_col h.supplied.1 A) y
    rw [read_g,parents,R5Z.Phys.row,R5Z.Phys.raw,h.start]
    change [p,0][cursor [Tree.empty,Tree.empty] unitQ]? = some (0 : ℕ);simp [unitQ,cursor,cursor_nil_right]
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
  rw [R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,h.num_eq,h.col mo (by rw [ColAddr.resolve_num r];exact hi)]

theorem upward (m : b ∈ d.colAddrs)
    (t : Chain d b W i q) (z : W ≠ [] ∨ 0 < q) :
    GPath E (underCol c b) (changeQ A W) (ren A i) (ren A q) := by
  induction t with
  | refl => exact .refl
  | tail _ u ih =>
    obtain ⟨j,o,rfl,b',v⟩ := u
    refine (ih (.inr (by omega))).tail ?_
    rw [ren_pos h.pos]
    have a : changeQ A W ≠ [] ∨ 0 < j := by
      rcases z with x|x
      · left;simpa [changeQ]
      right;by_contra! y;obtain rfl := Nat.eq_zero_of_le_zero y
      obtain rfl := zero_addr (ColAddr.resolve_num b')
      obtain ⟨cs,k⟩ := h.supplied.1.start
      rw [g,rest,List.head?_drop,localRow,priceRow,List.getElem?_map,Option.map_map] at v
      obtain ⟨e,r,j⟩ := Option.map_eq_some_iff.mp v
      have b : d.colAt (outer 0) = some doubleRoot := by change d.cols[0]? = _;rw [k];rfl
      rw [R5Z.Phys.raw,b,Option.getD_some] at r
      have a := List.mem_of_getElem? r;simp [doubleRoot,lowRoot] at a;subst e;exact x.ne' j.symm
    apply (h.edge m b' a).mpr
    rw [read_edge];exact ⟨_,spot_resolve A b',by rw [spot_g h.pos,v];rfl⟩
end Child
end R5ZRaiseImageBT
