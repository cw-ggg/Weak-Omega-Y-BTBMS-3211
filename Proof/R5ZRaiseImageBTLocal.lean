import R5ZRaiseImageBTRule
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRenameBTFull (Rule Ticket cursorAt Cover col_mem)
open R5WReselectReview (Cut)
variable {E F X Y : Forest} {x : Cut} {c o : ColAddr} {p q i k : ℕ} {cs : List Column}

/-- 仅移号，不作帽末笔的删改。 -/
abbrev body (Y : Forest) := Y.cols.tail.map (Tree.mapCol Nat.succ)
abbrev rebuildHead (Y : Forest) : Forest := .node (doubleRoot :: body Y)

theorem regular_tail (s : Strong x.val.val) :
    x.val.val.cols = [] :: x.val.val.cols.tail ∧ [] ∉ x.val.val.cols.tail := by
  obtain ⟨cs,h,v⟩ := clean_cols ((strong_raw _).mp s).1
  rw [h,List.tail_cons];exact ⟨rfl,v⟩

theorem first_only (s : Strong x.val.val) (m : c ∈ x.val.val.colAddrs)
    (r : R5Z.Phys.raw x.val.val c = []) : c = outer 0 := by
  obtain ⟨C,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,t,Option.getD_some] at r;subst C
  have n : c.path = [] := by_contra fun v => inside_ne (std_inL x.val.property).2.1 t v rfl
  obtain ⟨π,i⟩ := c;change π = [] at n;subst π
  cases i with
  | zero => rfl
  | succ i =>
    change x.val.val.cols[i+1]? = _ at t
    rw [(regular_tail s).1,List.getElem?_cons_succ] at t
    exact ((regular_tail s).2 (List.mem_of_getElem? t)).elim

theorem paint_eq (s : Strong x.val.val) : paintAll 1 0 x.val.val.cols = lowRoot :: body x.val.val := by
    conv_lhs => rw [(regular_tail s).1,paintAll,List.map_cons]
    congr 1
    apply List.map_congr_left
    intro C m
    rw [paint_ne (by rintro rfl;exact (regular_tail s).2 m)]
    rw [raiseCol,push,show shiftVal 0 1 = Nat.succ by funext i;simp [shiftVal]]
theorem frame (s : Strong x.val.val) :
    Frame (.node ([]::lowRoot::body x.val.val)) (outer 1) 0 x.val.val := by
  have a := paint_eq s
  refine ⟨by decide,?_⟩
  change segment 0 (lowRoot::body x.val.val) = paintAll 1 0 x.val.val.cols
  rw [← a,paint_segment (by decide : 0 < 1)]

theorem inner_rule (s : Strong x.val.val) (f : Frame F (outer 1) 0 x.val.val)
    (u : Twin F E) (m : c ∈ x.val.val.colAddrs) : Rule E (underCol (outer 1) c) := by
  by_cases z : c = outer 0
  · subst c;exact start_rule u.second
  have ne : R5Z.Phys.raw x.val.val c ≠ [] := fun r => z (first_only s m r)
  have b : 0 < c.num 0 := Nat.pos_of_ne_zero (fun t => z (R5ZBTAdmit.zero_addr t))
  have hi : 1 < (underCol (outer 1) c).num 0 := by rw [num,outer_num];omega
  refine u.transfer (R5ZRenameBTFull.internal f x.val.property m ne) (by omega)
    (by intro eq;rw [eq,outer_num] at hi;omega) ?_
  intro i q t
  rw [f.ps ne,List.getElem?_map] at t
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp t
  rw [outer_num];omega

theorem local_head (s : Strong x.val.val) : R5ZRenameBT.Local (rebuildHead x.val.val) := by
  apply R5ZRenameBTFull.local_of_rules
  rw [R5ZRenameBTFull.root_table]
  let cs := body x.val.val
  let E : Forest := .node ([]::doubleRoot::cs)
  have a : Cover E (outer 0) [[]] := R5ZRenameBTFull.single_cover
    (R5ZRenameBTFull.root_rule_empty _ rfl) (by simp)
  have b : Cover E (outer 1) (doubleRoot::cs) := by
    intro c m
    by_cases j : underCol (outer 1) c = outer 1
    · rw [j];exact start_rule rfl
    have t : E.colAt (underCol (outer 1) c) = (Tree.node (doubleRoot::cs) : Forest).colAt c := by
      obtain ⟨π,i⟩ := c;cases π with
      | nil => simp [E,underCol,Tree.colAt,Tree.forestAt,Tree.cols,Nat.add_comm]
      | cons v π => cases v;simp [E,underCol,colAt_node_cons,Nat.add_comm]
    rw [Tree.mem_colAddrs_iff,← t,← (twin cs).same _ j] at m
    apply inner_rule s (frame s) (twin cs)
    apply R5ZRenameBTFull.paint_mem 0 1
    rw [paint_eq s,Tree.mem_colAddrs_iff]
    obtain ⟨π,i⟩ := c;cases π with
    | nil => simpa [underCol,Tree.colAt,Tree.forestAt,Tree.cols,Nat.add_comm,cs] using m
    | cons v π => cases v;simpa [underCol,colAt_node_cons,Nat.add_comm,cs] using m
  intro c m
  have z := R5ZRenameBTFull.append_cover a (ds:=doubleRoot::cs) b c m
  have j : underCol (outer 0) c = c := by
    obtain ⟨π,i⟩ := c;cases π with
    | nil => simp [underCol]
    | cons v π => cases v;simp [underCol]
  rw [j] at z;exact z
end R5ZRaiseImageBT
