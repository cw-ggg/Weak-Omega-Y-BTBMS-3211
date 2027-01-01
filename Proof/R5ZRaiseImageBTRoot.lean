import R5ZRaiseImageBTCover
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
open R5ZRenameBTFull (height_cols root_table append_cover single_cover nil_cover)

abbrev Tail (R : Layer → Forest → Prop) (cs ds : List Column) :=
  Align R [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id) 2 cs ds

theorem move_tail (a : AtRoot R D Y) : Tail R D.cols.tail (body Y) := by
  have h := R5ZRaiseNativeBT.relocate a move 2 (by decide)
  rw [R5ZRenameBTFull.colsUp,show shiftVal 1 0 = id from funext (shiftVal_zero 1),
    show Tree.mapCol (α:=ℕ) id = id from funext treeMapCol_id,List.map_id] at h
  have eq : shiftVal 0 1 = Nat.succ := by funext x;simp [shiftVal]
  rw [R5ZRenameBTFull.colsUp,eq] at h;exact h

abbrev fullTab (cs : List Column) : Forest := Tree.node ([]::doubleRoot::cs)

theorem initial_route (a : Law (fullTab ds)) (h : Tail R cs ds) :
    Route R (fullTab cs) (fullTab ds) (outer 2) (outer 2) [some 0,some 1] [some 0,some 1]
      (extend [some 0] [some 0] id) := by
  let slots : Slots := [(0,Tree.empty,Tree.empty),(0,Tree.empty,Tree.empty)]
  have z : Mirror R (fullTab cs) (fullTab ds) (outer 1) (outer 1) [some 0] [some 0] id := by
    intro p l k;have b : p < 1 := l.lt;omega
  have place : Place R (fullTab cs) (fullTab ds) (outer 1) (outer 1) [some 0] [some 0] id 1 slots := by
    refine ⟨⟨by decide,root_link,?_,?_⟩,rfl,rfl,rfl,rfl,h⟩
    · intro e m;simp [slots] at m;subst e;exact ⟨0,rfl⟩
    intro e m;simp [slots] at m;subst e;exact .nil
  have b := z.push place rfl (by intro y;exact (lt_irrefl _ y).elim) (.inl rfl)
  exact route_direct a.legal b (root_link.push 1) rfl rfl ⟨0,rfl⟩ rfl ⟨1,rfl⟩ rfl ⟨1,rfl⟩ rfl

theorem full_rules (h : Cover (fullTab cs) (outer 2) cs) : ∀ c ∈ (fullTab cs).colAddrs, Rule (fullTab cs) c := by
  have a : Cover (fullTab cs) (outer 0) [[]] := single_cover (R5ZRenameBTFull.root_rule_empty _ rfl) (by simp)
  have b : Cover (fullTab cs) (outer 1) [doubleRoot] := by
    apply single_cover (start_rule rfl)
    intro i e j;have m := List.mem_of_getElem? j;simp [doubleRoot,lowRoot] at m;subst e;exact nil_cover _ _
  intro c m
  have t := append_cover a (ds:=doubleRoot::cs) (append_cover b h) c m
  have j : underCol (outer 0) c = c := by
    obtain ⟨π,i⟩ := c;cases π with
    | nil => simp [underCol]
    | cons v π => cases v;simp [underCol]
  rwa [j] at t

variable {B : Book} {w : List Forest}

theorem Candidate.local (v : Candidate B w D) (u : Input B w) (k : ∀ l ∈ (lifted D).2, ∀ d ∈ l.kids, d < D) :
    R5ZRenameBT.Local D := by
  have check : Checked D [none,some 0] 1 D.cols.tail :=
    ⟨by simp [NoZero,Live],by decide,v.safe,fun _ m => ⟨(v.solid _ m).1,k _ m⟩⟩
  obtain ⟨q,s,_⟩ := u.valid.decode
  obtain ⟨x,t⟩ := R5ZPaste.check_iff.mp q
  have al := move_tail v.aligned;rw [t] at al s
  have a := R5ZRenameBTFull.law (real (x:=x) s).1
  rw [root_table] at a
  have head : follow (fullTab D.cols.tail) (outer 1) = (rem 1 D).cols := by rw [rem,shift_zero];rfl
  have r := cover (price_order u.legal.order) a v.block (by rfl) head rfl al
    (initial_route a al) (outer_resolve (by decide)) check rfl rfl rfl
  apply R5ZRenameBTFull.local_of_rules
  have h : D.cols = doubleRoot :: D.cols.tail := by obtain ⟨cs,g⟩ := v.block.start;rw [g,List.tail_cons]
  rw [root_table,h];exact full_rules r

theorem Candidate.real (v : Candidate B w D) (u : Input B w) (k : Strict B w) : RealHead D :=
  (v.real_iff u).mpr (v.local u ((v.strict_iff u.legal).mp k))
end R5ZRaiseImageBT
