import R5ZRaisedBTWord
/-! 共同比较可直接对无切口的共尾表作出，因此无需另验整表上界。 -/
set_option maxHeartbeats 1900000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5WEqualityWindow (term forest earlier)
open R5WReselectReview (Cut)
variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ} {b : Book} {d y : Forest}

def twice (p : ℕ) : Column := [(p,.empty),(p,.empty)]

theorem ladder (m : ℕ) (a : Live s 2) (l : f 2 = 1) :
    Align R s t f n (List.replicate m (twice 2)) (List.replicate m (twice 1)) := by
  induction m generalizing s t f n with
  | zero => exact .nil
  | succ m ih =>
    let es : Slots := [(2,.empty,.empty),(2,.empty,.empty)]
    have h : dst f es = twice 1 := by simp [dst,es,l,twice]
    rw [List.replicate_succ,List.replicate_succ]
    nth_rw 1 [← h]
    refine .keep es rfl (by rw [h];rfl) ?_ ?_ (ih (f:=R5ZZoneBTRun.extend s t f) (a.append [some n]) (by rw [R5ZZoneBTRun.extend,if_pos a.lt,l]))
    · simp only [es,List.mem_cons,List.not_mem_nil,or_false,or_self];rintro _ rfl;exact a
    simp only [es,List.mem_cons,List.not_mem_nil,or_false,or_self];rintro _ rfl;exact .nil

theorem cap_ladder (n : ℕ) : capBT (.node (List.replicate (n+1) (twice 1))) =
    .node (List.replicate (n+1) (twice 2)) := by
  have e : capCol capBT (twice 1) = twice 2 := by
    change capCol capBT ([(1,.empty)] ++ [(1,.empty)]) = _
    rw [cap_col,tip,if_neg (by simp),cap_empty];rfl
  rw [List.replicate_succ',cap_snoc,List.map_replicate,e,List.replicate_succ'];rfl

theorem limit_align (n : ℕ) : AtRoot R (lift (limitAt n)) (limitAt n) := by
  have e : lift (limitAt n) = .node [doubleRoot,[(1,.node (List.replicate (n+1) (twice 2)))]] := by
    let H := Tree.node (List.replicate (n+1) (twice 1))
    change Tree.node (doubleRoot :: (capBT (.node ([] ++ [[(0,H)]]))).cols) = _
    rw [cap_snoc,show [(0,H)] = [] ++ [(0,H)] from rfl,cap_col,tip,if_neg (by simp [Keep])]
    unfold H;rw [cap_ladder];rfl
  rw [e]
  let es : Slots := [(1,.node (List.replicate (n+1) (twice 2)),.node (List.replicate (n+1) (twice 1)))]
  refine Align.keep es (by unfold es;rw [List.replicate_succ];rfl)
    (by unfold es;rw [List.replicate_succ];rfl) ?_ ?_ .nil
  · intro e m;obtain rfl := List.mem_singleton.mp m;exact ⟨0,rfl⟩
  intro e m;obtain rfl := List.mem_singleton.mp m;exact ladder _ ⟨1,rfl⟩ rfl

theorem limit_clean (n : ℕ) : Strong (limitAt n) := by
  rw [← R5ZPaste.plain_iff];simp [R5ZPaste.plain,limitAt,Tree.cols,lowRoot,Tree.empty]

theorem Raised.bound (r : Raised b d y) : y < limitAt (mu d+1) := by
  let a : Cut := ⟨term (mu d+1),earlier _⟩
  have eq : limitAt (mu d+1) = a.val.val := (forest _).symm
  have s : Strong a.val.val := by rw [← eq];exact limit_clean _
  have c := ((strong_raw _).mp s).1
  have l : d < lift a.val.val := by
    obtain ⟨x,g⟩ := R5ZBTFirst.best_native r.block
    have t := best_size r.block.1;rw [g] at t
    have k := R5ZRaisedBT.bound t;rw [← g,eq] at k
    exact lt_of_not_ge fun v => k.not_ge ((primary_lower c r.block.1 v).trans (best_primary r.block.1))
  have v := (R5ZTreeBT.tails_lt r.block.1 (lift_block c)).mp l
  rw [← eq] at v
  have k := (compare_all (price_order r.order) r.align start_link (limit_align _)).lt.mp v
  conv_lhs => rw [r.start]
  rw [fullHead,limitAt,board_lt]
  exact List.Lex.cons k

def Interior (y : Forest) := InL y ∧ R5ZBTMaterial.Ordered y

theorem Raised.local_iff (r : Raised b d y) : Local y ↔ Interior y := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ?_⟩
  rw [R5ZRaisedBT.local_iff,R5ZPaste.check_iff]
  apply R5ZBTMaterial.native_of_order (x:=⟨term (mu d+1),earlier _⟩) h.1 h.2
  change y ≤ (term _).val;rw [forest];exact r.bound.le
end R5ZRaisedBT
