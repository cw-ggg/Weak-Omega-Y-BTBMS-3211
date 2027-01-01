import R5ZRaiseImageBTInside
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

theorem pay_active (e : E.colAt c = some (pair p)) (t : E.colAt w = some C)
    (ne : C ≠ []) (port : trigger true C = none) (hp : ∀ y ∈ C, 0 < y.1) (i : ℕ) :
    Ticket E c w 1 i := by
  obtain ⟨q,H,m,g⟩ := reply ne (port_none port) (w.num 0)
  have j : cursorAt E c w 1 = R5Z.BT.pos (priceRow (w.num 0) C) unitQ := by
    rw [cursorAt,R5Z.Phys.row,query,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,e,t];rfl
  have y : ∃ H, C[cursorAt E c w 1]? = some (q,H) := by rw [j];simpa [respond,R5ZSupportBT.whole] using g
  obtain ⟨_,y⟩ := y
  obtain ⟨u,v⟩ := List.getElem?_eq_some_iff.mp y
  rw [Ticket,suffix,suffix,ker_shift_node,List.map_cons,board_lt,R5Z.Phys.raw,R5Z.Phys.raw,e,t,
      Option.getD_some,Option.getD_some,List.drop_eq_getElem_cons u,v,treeMapCol_eq_map,List.map_cons]
  apply List.Lex.rel
  apply List.Lex.rel
  apply Prod.Lex.lt_iff.mpr;left
  have a : 0 < q := hp _ m
  change 0 < shiftVal i _ q;unfold shiftVal;split <;> omega

theorem pay_rem (e : E.colAt c = some (pair p)) (t : E.colAt (outer 1) = some doubleRoot)
    (head : follow E (outer 1) = (rem 1 D).cols) (u : DoubleBlock D) (v : DoubleBlock d)
    (pos : 1 < c.num 0) (f : follow E c = (rem (c.num 0) d).cols ++ ds)
    (ex : Exit (p+1) ds) (k : p < c.num 0) (lt : d < D) : Ticket E c (outer 1) 1 1 := by
  have l := (R5ZTreeBT.rem_lt (r:=1) (by decide) pos.le v u).mpr lt
  have j : cursorAt E c (outer 1) 1 = 1 := by
    rw [cursorAt,R5Z.Phys.row,query,R5Z.Phys.row,R5Z.Phys.raw,R5Z.Phys.raw,e,t]
    change cursor [Tree.empty,Tree.empty] unitQ = 1;simp [unitQ,cursor,cursor_nil_right]
  rw [Ticket,suffix,suffix,j,f,head,R5Z.Phys.raw,R5Z.Phys.raw,e,t,ker_shift_node,List.map_cons,board_lt]
  apply List.Lex.cons
  have sh : shift 1 (c.num 0-1) (rem 1 D) = rem (c.num 0) D := by
    unfold rem shift;rw [treeMap_map];congr 1;funext i;simp [shiftVal]
  rw [sh] at l
  rw [← ker_map_cols,show Tree.map (shiftVal 1 (c.num 0-1)) (rem 1 D) = _ from sh]
  have g := R5ZTreeBT.high_shift k u
  have h := (board_lt _ _).mp (show Tree.node (rem (c.num 0) d).cols < Tree.node (rem (c.num 0) D).cols by
    rw [R5ZPaste.node_cols,R5ZPaste.node_cols];exact l)
  have z := R5ZTreeBT.stable_lt (xs:=ds) (ys:=[]) h (by
    intro C m B bs y
    have a := g C m;rw [y] at ex
    cases C with
    | nil => contradiction
    | cons x xs =>
      cases B with
      | nil => exact List.Lex.nil
      | cons b bs => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl ((ex b.1 rfl).trans_le (of_decide_eq_true a)))))
  rw [List.append_nil] at z;exact z

theorem at_pair (e : E.colAt c = some (pair p)) (l : Live s p) (pos : 0 < p)
    (k : p < c.num 0) (act : Active E c s) (start : Start E c p) (t : Ticket E c (outer 1) 1 1) : Rule E c := by
  have slot {i q X} (r : E.entryAt ⟨c,i⟩ = some (q,X)) : (q = p ∨ q = 0) ∧ X = Tree.empty := by
    rw [Tree.entryAt,e,Option.bind_some] at r
    have v := List.mem_of_getElem? r;simp [pair,bare,lowRoot] at v;grind
  have y : query E c 1 = unitQ := by rw [query,R5Z.Phys.row,R5Z.Phys.raw,e];rfl
  have z : cutStart E c 1 = p := by rw [cutStart,parents,e];rfl
  constructor
  · intro i q H r;rcases (slot r).1 with rfl|rfl <;> omega
  · intro i q H r;rw [(slot r).2];simp [Tree.empty,Tree.cols]
  · intro i x y a b
    rw [R5Z.Phys.raw,e] at a b
    cases i with
    | zero => obtain rfl := Option.some.inj a;obtain rfl := Option.some.inj b;exact .inl pos
    | succ i => simp [pair,bare,lowRoot] at b
  · intro i q r
    rw [parents,e] at r
    rcases i with _|_|i
    · obtain rfl := Option.some.inj r;exact start.reach
    · obtain rfl := Option.some.inj r;apply of_along y;rw [z];exact act.toZero l pos
    simp [pair,bare,lowRoot] at r
  · intro i q H w j d G r _ g u;rw [(slot r).2];exact R5ZRenameBTFull.owner_large (col_mem e) g u
  intro v w k i hp up path r
  obtain ⟨_,n,u⟩ := isUpward_iff_parents_D7.mp up
  rw [parents,e] at n;change k ≤ 2 at n
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact start.cuts v _ _ path r (u p (by rw [parents,e];rfl))
  · have m := to_along path y;rw [z] at m
    rcases (show 1 ≤ i from hp).eq_or_lt with rfl|j
    · obtain rfl := Option.some.inj (r.symm.trans act.first);exact t
    obtain ⟨o,C,g,b,y,x,d⟩ := act.above i (act.walk l hp m v) j
    obtain rfl := Option.some.inj (g.symm.trans r)
    exact pay_active e b y x (fun a g => (d a g).2.1) _
  have h := path_le v path
  rw [cutStart,parents,e] at h;exact (hp.not_ge h).elim
end R5ZRaiseImageBT
