import R5ZRaiseNativeBTCover
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Law law rules root_table root_rule_empty)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem base_entry (a : Law (adjoin rootBT X)) (u : DoubleBlock X)
    (start : Y = fullHead (dropBase Y)) (l : AtRoot R X Y) :
    Entry R (adjoin rootBT X) Y (outer 2) (outer 1) [none,some 0] [some 0] (·-1) := by
  have one (p) (h : Live [none,some 0] p) : p = 1 := by
    have t : p < 2 := h.lt;cases p with
    | zero => obtain ⟨_,h⟩ := h;simp at h
    | succ => omega
  refine entry_direct a.legal ?_ start_link rfl rfl ?_ ⟨0,rfl⟩ rfl
  · intro p h hp;rw [one _ h] at hp;exact (lt_irrefl 0 hp).elim
  refine ⟨⟨0,rfl⟩,rfl,?_,?_,outer_resolve (by decide),?_⟩
  · obtain ⟨cs,k⟩ := u.start
    rw [root_table,k];rfl
  · rw [start];rfl
  rw [root_table]
  change Align R _ _ _ _ (X.cols.drop 1) (Y.cols.drop 1)
  rw [List.drop_one,List.drop_one];exact l

theorem totals (h : ∀ z ∈ F.colAddrs, Total F z) : Interior F := by
  have g := rules (fun z m => (h z m).rule)
  refine ⟨g,?_⟩
  intro z w k p up _ path r
  have a := h _ (isUpward_iff_parents_D7.mp up).1
  rcases Nat.eq_zero_or_pos p with rfl|pos
  · exact a.zero g.1 up path r
  exact (a.rule.cuts g.1 pos up path r).le

theorem installed_interior (u : Supplied X) (start : Y = fullHead (dropBase Y)) (l : AtRoot R X Y)
    (ord : Preserves R) (real : Prices R Y) (sY : Strong Y) : Interior Y := by
  have a := law u
  have e := base_entry a u.1 start l
  have body := cover ord real sY a l e (by rw [root_table];change X.cols.drop 1 = _;rw [List.drop_one]) (by change Y.cols.drop 1 = _;rw [List.drop_one])
  have root : Total Y (outer 0) := by
    refine ⟨root_rule_empty _ e.anchor.newcol,?_⟩
    intro _ _ _ _ _ r;have t := ColAddr.resolve_lt r;rw [outer_num] at t;omega
  have all : Cover Y (outer 0) ([]::Y.cols.tail) :=
    append_cover (cs:=[[]]) (ds:=Y.cols.tail) (single_cover root (by simp)) body
  apply totals
  intro z m
  have h : (Tree.node ([]::Y.cols.tail) : Forest) = Y := start.symm
  have v := all z (by rw [h];exact m)
  have eq : underCol (outer 0) z = z := by
    obtain ⟨π,i⟩ := z;cases π with
    | nil => simp [underCol]
    | cons a π => cases a;simp [underCol]
  rw [eq] at v;exact v

open R5WReselectReview (Cut)

/-- 用实际充价树上全部高名下标之和加一控制每个下标。 -/
theorem price_bound {b : Book} {w : Layer} (h : Charged b w Y) :
    ∃ x : Cut, Y = x.val.val ∧ ∃ i, Y < R5ZFan.finite i := by
  obtain ⟨a,x,_,v,rfl,q⟩ := h.price
  let i := (R5Z.Charge.trace a).sum+1
  have bound := v.bound (i:=i) (fun _ m => Nat.lt_succ_of_le (List.le_sum_of_mem m))
  obtain ⟨z,r,_,k⟩ := finite_rank (b.old.length+i)
  refine ⟨x,rfl,b.old.length+i,?_⟩
  rw [r];exact (R5TriProbe.compare _ _).mp ((q.trans_lt bound).trans_eq k.symm)

theorem finite_or_above (u : ∀ C ∈ cs, C ≠ [] ∧ C ≠ lowRoot) (n : ℕ)
    (t : board cs ≤ board (List.replicate n doubleRoot)) : ∃ m, cs = List.replicate m doubleRoot := by
  induction cs generalizing n with
  | nil => exact ⟨0,rfl⟩
  | cons C cs ih =>
    cases n with
    | zero => exact ((List.nil_lt_cons _ _).not_ge t).elim
    | succ n =>
      rw [List.replicate_succ] at t
      obtain ⟨h,v⟩ := List.forall_mem_cons.mp u
      have y := cons_cases t
      have z : tokens C ≤ tokens doubleRoot := y.elim le_of_lt (fun a => a.1.le)
      obtain rfl := ((shortest z).resolve_left h.1).resolve_left h.2
      obtain ⟨m,rfl⟩ := ih v n (y.resolve_left (lt_irrefl _)).2
      exact ⟨m+1,(List.replicate_succ).symm⟩

theorem interior {b : Book} (r : Raised b X Y) (u : RealHead X) : Interior Y := by
  by_cases rich : ∀ i, R5ZFan.finite i < Y
  · refine installed_interior r.block r.start r.align (price_order r.order) ?_ (r.strong u).1
    intro w y g
    obtain ⟨x,e,i,h⟩ := price_bound g
    exact ⟨x,e,h.trans (rich i)⟩
  push Not at rich
  obtain ⟨i,k⟩ := rich
  have high := r.align.outer start_link ⟨0,rfl⟩ rfl (R5ZRaisedBT.outer u)
  conv_lhs at k => rw [r.start]
  rw [fullHead,dropBase,Tree.cols,R5ZFan.finite,board_le] at k
  obtain ⟨m,h⟩ := finite_or_above high (i+1) ((cons_cases k).resolve_left (lt_irrefl _)).2
  apply r.local_iff.mp
  rw [R5ZRaisedBT.local_iff,R5ZPaste.check_iff]
  rw [r.start,fullHead,dropBase,Tree.cols,h]
  cases m with
  | zero => obtain ⟨x,g,_⟩ := R5ZBTAdmit.root_exists;exact ⟨x,g.symm⟩
  | succ m => obtain ⟨x,g,_⟩ := finite_rank m;exact ⟨x,g⟩
end R5ZRaiseNativeBT
