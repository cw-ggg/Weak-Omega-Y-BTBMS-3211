import R5ZRaiseImageBTChannel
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
open R5ZBTAdmit (Chain changeQ ren_pos localRow spot_g spot_query spot_start lower_along due)

theorem down (m : b ∈ d.colAddrs) (ve : CondV E) {W : List Key}
    (t : GPath E (underCol c b) (changeQ A W) (ren A i) q) (hq : 0 < q)
    (u : changeQ A W ≠ [] ∨ A.cols.length < q) :
    ∃ j, q = ren A j ∧ Chain d b W i j := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | @tail j q _ e ih =>
    have l := edge_lt ve e
    obtain ⟨a,rfl,chain⟩ := ih (hq.trans l) (u.imp_right (fun k => k.trans l))
    cases a with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ a =>
      rw [ren_pos h.pos] at l e
      have y : A.cols.length+a < (underCol c b).num 0 := by obtain ⟨_,r,_⟩ := e;exact ColAddr.resolve_lt r
      rw [num,h.size] at y
      obtain ⟨o,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 b a).mpr ⟨by omega,by omega⟩)
      have t := (h.edge m r (u.imp_right (fun j => by omega))).mp e
      obtain ⟨_,r',j⟩ := (read_edge _ _ _ _ _).mp t
      obtain rfl := Option.some.inj (r'.symm.trans (spot_resolve A r))
      rw [spot_g h.pos] at j
      obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp j
      exact ⟨_,rfl,chain.tail ⟨_,_,rfl,r,k⟩⟩

theorem move_along (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (e : (parents E (underCol c b))[k]? = some q) :
    Along E (underCol c b) k q := by
  rw [h.ps m n] at e
  have u := h.law.2.2.2.1 _ ((spot_mem _ _ _).mpr m) k q e
  have ne : b.num 0 = 0 → k ≠ 0 := fun z => (n.ne' z).elim
  obtain ⟨j,rfl,y⟩ := lower_along h.pos h.law.1 ne u
  apply of_along ((h.ask m n k).trans (spot_query h.pos _ _ _))
  rw [h.cut m n,spot_start h.pos _ _ ne]
  apply h.upward m y
  cases k with
  | zero =>
    obtain ⟨i,t,l⟩ := h.head m n
    obtain rfl := Option.some.inj (t.symm.trans e)
    right;by_contra! z;obtain rfl := Nat.eq_zero_of_le_zero z
    exact h.pos.not_ge l
  | succ k =>
    have q := query_nonempty (Nat.succ_pos k) (List.getElem?_eq_some_iff.mp e).1.le
    rw [spot_query h.pos] at q;left;intro w;rw [w] at q;exact q rfl

theorem move_cut (m : b ∈ d.colAddrs) (n : 0 < b.num 0) (ve : CondV E) (hp : 0 < q)
    (up : IsUpward E (underCol c b) k q) (path : Along E (underCol c b) k q)
    (res : (underCol c b).resolve 0 q = some w) :
    ∃ i o, b.resolve 0 i = some o ∧ w = underCol c o ∧ q = A.cols.length+i ∧
      (k = 0 → 0 < i) ∧ Ticket (adjoin A d) (spot A b) (spot A o) k q := by
  have ne : b.num 0 = 0 → k ≠ 0 := fun z => (n.ne' z).elim
  have a := (h.ask m n k).trans (spot_query h.pos _ _ _)
  have j := to_along path a;rw [h.cut m n,spot_start h.pos _ _ ne] at j
  obtain ⟨_,t,g⟩ := isUpward_iff_parents_D7.mp up
  have hi : k = 0 → A.cols.length < q := by
    rintro rfl;obtain ⟨i,y,l⟩ := h.head m n
    exact l.trans_lt (g _ (by rw [h.ps m n];exact y))
  obtain ⟨i,rfl,chain⟩ := h.down m ve j hp (by
    rcases Nat.eq_zero_or_pos k with rfl|k
    · exact .inr (hi rfl)
    left;rw [← a];exact query_nonempty k t)
  cases i with
  | zero => exact (Nat.lt_irrefl _ hp).elim
  | succ i =>
    have l := ColAddr.resolve_lt res
    rw [ren_pos h.pos,num,h.size] at l
    obtain ⟨o,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 b i).mpr ⟨by omega,by omega⟩)
    have ur : R5ZBTAdmit.Up A d b k (i+1) := by
      rw [h.ps m n] at t g
      exact isUpward_iff_parents_D7.mpr ⟨(spot_mem _ _ _).mpr m,t,g⟩
    rw [ren_pos h.pos] at res hi
    refine ⟨i,o,r,Option.some.inj (res.symm.trans (h.up_resolve r)),ren_pos h.pos _,fun k => by have := hi k;omega,?_⟩
    apply (R5ZRenameBT.test_at h.pos m r).mp
    have b' := R5ZBTAdmit.up_transfer rootBT ur
    refine R5ZRenameBT.interior h.supplied b' ?_ chain r
    rintro rfl
    have v := R5ZRenameBTFull.law h.supplied
    obtain ⟨q,x⟩ := v.nonempty _ ((spot_mem rootBT _ _).mpr m)
      (by rw [spot,num,outer_num];omega)
    exact first_level v.legal.2.1 x ((isUpward_iff_parents_D7.mp b').2.2 _ x).le rfl
end Child
end R5ZRaiseImageBT
