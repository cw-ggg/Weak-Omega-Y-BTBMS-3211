import R5ZRaiseImageBTTicket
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

theorem ent (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (j : ℕ) :
    E.entryAt ⟨underCol c b,j⟩ = (adjoin A d).entryAt ⟨spot A b,j⟩ := by
  rw [Tree.entryAt,Tree.entryAt,h.col m n]

theorem ret (m : b ∈ d.colAddrs) (n : 0 < b.num 0)
    (a : E.entryAt ⟨underCol c b,i⟩ = some (q,X)) (r : (underCol c b).resolve 0 q = some w)
    (t : w.container (underCol c b) = some ⟨w,j⟩) (y : E.entryAt ⟨w,j⟩ = some (k,Y)) :
    relKey ((underCol c b).num 0) X < relKey (w.num 0) Y := by
  rw [h.ent m n] at a
  obtain ⟨q',_,_,rfl,_⟩ := R5ZBTAdmit.pull_entry a
  cases q' with
  | zero =>
    obtain rfl := R5ZBTAdmit.zero_addr (ColAddr.resolve_num r)
    rw [Tree.entryAt,h.root,Option.bind_some,List.getElem?_nil] at y;contradiction
  | succ q =>
    rw [R5ZBTAdmit.ren_pos h.pos] at r a
    have lt := ColAddr.resolve_lt r;rw [num,h.size] at lt
    obtain ⟨o,s⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 b q).mpr ⟨by omega,by omega⟩)
    obtain rfl := Option.some.inj (r.symm.trans (h.up_resolve s))
    rw [container_underCol] at t
    obtain ⟨⟨o',j'⟩,u,v⟩ := Option.map_eq_some_iff.mp t
    obtain rfl : o' = o := container_col u
    obtain rfl : j' = j := congrArg EntryAddr.idx v
    have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp s).1
    have z : 0 < o'.num 0 := by
      by_contra! g
      obtain rfl := R5ZBTAdmit.zero_addr (Nat.eq_zero_of_le_zero g)
      have con : (spot A (outer 0)).container (spot A b) = some ⟨spot A (outer 0),j'⟩ := by
        rw [spot,container_underCol,u];rfl
      have l := container_idx_lt_F7 ((spot_mem A d b).mpr m) con
      rw [first_spot,actualKeys,first_col h.supplied.1] at l
      have col : (adjoin A d).entryAt ⟨spot A (outer 0),j'⟩ = some (0,Tree.empty) := by
        rw [Tree.entryAt,first_spot,first_col h.supplied.1,Option.bind_some]
        change j' < 2 at l;rcases j' with _|_|_ <;> first | rfl | omega
      have eq := R5ZRenameBTFull.owner_large ((spot_mem _ _ _).mpr m) con col
      exact (lt_irrefl (Tree.empty : Key) eq).elim
    rw [h.ent mo z] at y
    rw [h.num_eq,h.num_eq]
    exact in_return h.law a (spot_resolve A s) (by rw [spot,container_underCol,u];rfl) y

theorem inside (m : b ∈ d.colAddrs) (n : 0 < b.num 0) : Rule E (underCol c b) := by
  constructor
  · intro i q X a;rw [h.ent m n] at a
    rw [h.num_eq];exact (condV_iff_lt _).mp h.law.1 _ (mem_entry a) _ _ a
  · intro i q X a;rw [h.ent m n] at a
    rw [h.num_eq];exact fun _ k => in_height h.law a k
  · intro i u v a g
    rw [R5Z.Phys.raw,h.col m n] at a g
    exact h.law.2.2.1 _ ((spot_mem _ _ _).mpr m) i _ _ a g
  · intro i q a;exact h.move_along m n a
  · intro i q X w j k Y a r t y;exact h.ret m n a r t y
  exact fun ve _ _ _ hp up path res => h.inner_ticket m n ve hp up path res
end Child
end R5ZRaiseImageBT
