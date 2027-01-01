import R5ZRaiseImageBTFill
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll)
open R5ZRaisedBT (Outer)
variable {s t : Forward} {f : ℕ → ℕ} {p n : ℕ}
  {c : Column} {cs ds : List Column} {vs : List Layer}
open R5ZRaisedBT hiding outer
variable {d y : Forest} {b : Book}

theorem reverse_outer (r : Align (Charged b) s t f n cs ds) (w : Link s t f)
    (l : Live s 1) (z : f 1 = 0) (nz : NoZero s)
    (h : ∀ c ∈ ds, c ≠ [] ∧ c ≠ lowRoot) : ∀ c ∈ cs, stays 1 c = true ∧ trigger true c ≠ some 1 := by
  induction r with
  | nil => simp
  | @keep s t f n cs ds es g _ live _ _ _ ih =>
    have j := ih (w.push _) (l.append _) (by rw [extend,if_pos l.lt,z])
      (nz.push (by have := l.lt;omega)) (fun _ m => h _ (.tail _ m))
    refine List.forall_mem_cons.mpr ⟨⟨?_,by rw [g];simp⟩,j⟩
    cases es with
    | nil => exact ((h _ (.head _)).1 rfl).elim
    | cons a es =>
      have v := live a (.head _)
      exact decide_eq_true (Nat.pos_of_ne_zero (fun e => nz (e ▸ v)) : 1 ≤ a.1)
  | @gap s t f n cs ds p c xs ys a k _ eq price _ _ _ ih =>
    have b : 1 < p := by
      have j : f p ≠ 0 := by intro u;apply (h _ (.head _)).2;rw [u];rfl
      exact lt_of_not_ge fun t => j (le_antisymm
        (by rcases t.eq_or_lt with rfl|lt;exact z.le;exact (w.lt _ _ k l lt).le.trans z.le) (Nat.zero_le _))
    have tail := ih (w.skip _ _) (l.append _) z (fun m => nz (unskip m))
      (fun _ m => h _ (.tail _ (List.mem_append_right _ m)))
    have shape := price.ready.shape.blocks;rw [price.ready.back] at shape
    have hi := R5ZTreeBT.put_high k.lt shape;rw [eq] at hi
    rw [← List.cons_append];rw [List.forall_mem_append];refine ⟨?_,tail⟩
    intro a m;have ha := hi _ m
    constructor
    · cases a with
      | nil => contradiction
      | cons => exact decide_eq_true (b.le.trans (of_decide_eq_true ha))
    intro u;rcases trigger_iff.mp u with rfl|⟨_,rfl⟩ <;> exact b.not_ge (of_decide_eq_true ha)

theorem rev_shape {x : R5WReselectReview.Cut} (s : Strong x.val.val) (a : AtRoot (Charged b) (.node (doubleRoot::cs)) x.val.val) :
    DoubleBlock (.node (doubleRoot::cs)) ∧
    bare 1 ∉ cs ∧ pair 1 ∉ cs := by
  have p : ∀ c ∈ x.val.val.cols.tail, c ≠ [] ∧ c ≠ lowRoot := by
    intro c m
    exact ⟨fun e => (regular_tail s).2 (e ▸ m),fun e => s.2 (List.mem_of_mem_tail (e ▸ m))⟩
  have k := reverse_outer a start_link ⟨0,rfl⟩ rfl (by simp [NoZero,Live]) p
  exact ⟨⟨rfl,fun _ m => (k _ m).1⟩,fun m => (k _ m).2 rfl,fun m => (k _ m).2 rfl⟩
end R5ZRaiseImageBT
