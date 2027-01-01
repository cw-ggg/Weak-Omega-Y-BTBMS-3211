import R5ZBTAdmitAddr
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

open Relation
variable {W : List Key}

abbrev localRow (d : Forest) (a : ColAddr) := priceRow (a.num 0+1) (R5Z.Phys.raw d a)
def due (d : Forest) (a : ColAddr) (k : ℕ) := cutQuery (keys (localRow d a)) k
abbrev send (d : Forest) (a : ColAddr) (W : List Key) (p q : ℕ) :=
  ∃ i o, p = i+1 ∧ a.resolve 0 i = some o ∧ g (localRow d o) W = some q
abbrev Chain (d : Forest) (a : ColAddr) (W : List Key) := ReflTransGen (send d a W)
abbrev changeQ (A : Forest) (W : List Key) := W.map (kappa 1 (off A) 1)

theorem spot_keys (h : Present A) (d : Forest) (a : ColAddr) :
    keys (row (adjoin A d) (spot A a)) = changeQ A (keys (localRow d a)) := by
  rw [row,spot_raw,pos_num h]
  simp only [changeQ,localRow,keys,priceRow,treeMapCol_eq_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simpa only [one_mul,shift,ren] using relKey_shift 1 (off A) 1 (a.num 0+1) (by omega) e.2

theorem spot_query (h : Present A) (d : Forest) (a : ColAddr) (k : ℕ) :
    query (adjoin A d) (spot A a) k = changeQ A (due d a k) := by
  rw [query,due,cutQuery,cutQuery,spot_keys h,changeQ,changeQ,← List.map_take,nu_map (kappa_strictMono _ _ _)]

theorem spot_g (h : Present A) (d : Forest) (a : ColAddr) (W : List Key) :
    g (row (adjoin A d) (spot A a)) (changeQ A W) = (g (localRow d a) W).map (ren A) := by
  rw [read_g,pos,spot_keys h,changeQ,changeQ,cursor_map (kappa_strictMono _ _ _),spot_parents,List.getElem?_map]
  rw [g,rest,List.head?_drop,localRow,priceRow,List.getElem?_map,parents,List.getElem?_map,Option.map_map,Option.map_map,Option.map_map];rfl

theorem raise_path (h : Present A) (t : Chain d a W p q) :
    GPath (adjoin A d) (spot A a) (changeQ A W) (ren A p) (ren A q) := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,o,rfl,b,v⟩ := e
    apply ih.tail
    rw [read_edge,ren_pos h];exact ⟨_,spot_resolve A b,by rw [spot_g h,v];rfl⟩

theorem lower_path (h : Present A) (v : CondV (adjoin A d)) {z : ℕ}
    (t : GPath (adjoin A d) (spot A a) (changeQ A W) (ren A p) z) :
    ∃ q, z = ren A q ∧ Chain d a W p q := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨q,rfl,u⟩ := ih
    have l := edge_lt v e
    cases q with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ i =>
      obtain ⟨c,r,b⟩ := (read_edge _ _ _ _ _).mp e
      rw [ren_pos h] at r
      have z := ColAddr.resolve_lt r
      rw [spot,num_underCol,outer_num] at z
      obtain ⟨o,w⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
      obtain rfl := Option.some.inj (r.symm.trans (spot_resolve A w))
      rw [spot_g h] at b
      obtain ⟨r,g,rfl⟩ := Option.map_eq_some_iff.mp b
      exact ⟨_,rfl,u.tail ⟨_,_,rfl,w,g⟩⟩

def start (d : Forest) (a : ColAddr) (k : ℕ) :=
  if k = 0 then a.num 0 else ((parents d a)[k-1]?).getD 0

theorem spot_start (h : Present A) (d : Forest) (a : ColAddr) (t : a.num 0 = 0 → k ≠ 0) :
    cutStart (adjoin A d) (spot A a) k = ren A (start d a k) := by
  rw [cutStart,start,spot_parents,List.getElem?_map];split
  · next e =>
      have l : 1 ≤ a.num 0 := Nat.pos_of_ne_zero fun f => t f e
      rw [pos_num h,ren,shiftVal,if_pos l];omega
  cases (parents d a)[k-1]? <;> rfl

theorem raise_along (h : Present A) (t : a.num 0 = 0 → k ≠ 0)
    (r : Chain d a (due d a k) (start d a k) p) : Along (adjoin A d) (spot A a) k (ren A p) := by
  apply of_along (spot_query h _ _ _)
  rw [spot_start h _ _ t];exact raise_path h r

theorem lower_along (h : Present A) (v : CondV (adjoin A d)) (t : a.num 0 = 0 → k ≠ 0)
    (r : Along (adjoin A d) (spot A a) k p) :
    ∃ q, p = ren A q ∧ Chain d a (due d a k) (start d a k) q := by
  have b := to_along r (spot_query h _ _ _)
  rw [spot_start h _ _ t] at b;exact lower_path h v b
end R5ZBTAdmit
