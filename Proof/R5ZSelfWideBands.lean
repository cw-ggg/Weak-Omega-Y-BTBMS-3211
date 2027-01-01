import R5ZSelfWideWeak
/-! 任意有限次数的区间宽度由完整普通原表实现。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSelfWide
open R5ZSelfReverse (gate slim Ext interval)
open R5TriProbe (R)
open R5Global (plus)
open R5Series.Figure.Gate.Fall (powerB)
open R5WReselectReview (Cut)
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_fixed)
open Ordinal
noncomputable section
variable {n m d : ℕ}

abbrev A (n : ℕ) := R (slim n)

theorem slim_fixed (n : ℕ) : ω ^ A n = A n := by
  apply (R5ZFan.leaf_iff _).mp
  rw [slim,R5ZSelfWindow.slots,R5ZSelfWindow.strip]
  have h : R5ZFan.lowRoot ∉ (List.range n).map (fun i => R5ZFullPairRank.row i 0 true) := by
    intro l
    obtain ⟨i,_,e⟩ := List.mem_map.mp l
    simp [R5ZFullPairRank.row,R5ZFan.lowRoot] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R5Global.Level.RawClean,R4Validity.columns,R5ZSelfRank.array,BTBMS.Tree.cols,BTBMS.Tree.cols]
    simp [R4Validity.col_nil,R5ZFullPairRank.row]
    exact fun t => List.cons_ne_nil _ _ ((R4Validity.col_nil _).mp t.symm)
  · simp only [R5ZSelfRank.array,BTBMS.Tree.cols,List.cons_append,List.mem_cons,List.mem_append,h,false_or]
    simp [R5ZFan.lowRoot,List.replicate_succ]
  simp [R5ZSelfRank.array,BTBMS.Tree.cols,R5ZFan.rootBT]

theorem pos (n : ℕ) : 0 < A n := omega0_pos.trans (omega_small (slim_fixed n))

theorem low (n m : ℕ) : R (step m) < A (n+2) :=
  ((R5ZSelfWindow.placed 0 m).choose_spec.choose_spec.2.2.2.2.trans_le
    (R5ZSelfWindow.increasing.monotone (show 1 ≤ n+1 by omega))).trans (R5ZSelfReverse.lower _)

def span (n : ℕ) : ℕ → O → O :=
  Nat.rec (motive:=fun _ => O → O) id (fun _ f b => A n * f b)

theorem span_succ (n d : ℕ) (b : O) : span n (d+1) b = A n * span n d b := rfl

theorem formula (n d : ℕ) (b : O) : span n d b = (A n)^d * b := by
  induction d with
  | zero => rw [pow_zero,one_mul];rfl
  | succ d ih => rw [span_succ,ih,pow_succ',mul_assoc]

theorem bounded {b c : O} (e : ω ^ c = c) (l : A n < c) (h : b < c) (d : ℕ) : span n d b < c := by
  induction d with
  | zero => exact h
  | succ _ ih => exact mul_small e l ih

theorem base_lt (n d m : ℕ) : span (n+2) d (R (step m)) < R (post (n+2) 0) :=
  bounded (post_fixed _ _) (post_lower _ _) ((low n m).trans (post_lower _ _)) d

def exponent (n m : ℕ) : ℕ → BTBMS.Forest :=
  Nat.rec (motive:=fun _ => BTBMS.Forest) (step m).val.val (fun _ t => plus (slim n).val.val t)

theorem sum_small {a b : O} (h : b < a * ω) : a + b < a * ω := by
  have e : a + a * ω = a * ω := by
    calc
      a + a * ω = a * (1 + ω) := by rw [mul_add,mul_one]
      _ = a * ω := by rw [one_add_omega0]
  exact (add_lt_add_right h a).trans_eq e

theorem exp_ready (n m d : ℕ) : ∃ x : Cut, x.val.val = exponent (n+2) m d ∧
    R x < A (n+2) * ω ∧ ω ^ R x = span (n+2) d (R (step m)) := by
  induction d with
  | zero => exact ⟨_,rfl,(low _ _).trans_le (Ordinal.le_mul_left _ omega0_pos),step_fixed _⟩
  | succ d ih =>
    obtain ⟨x,e,l,f⟩ := ih
    obtain ⟨z,h⟩ := R5Global.Ordinary.clean_room
      (((R5ZFan.strong (slim (n+2))).mpr (.inr (slim_fixed _))).1)
    obtain ⟨v,g,r⟩ := h.add (c:=x) (l.trans_eq h.rank.symm)
    refine ⟨_,by rw [e] at g;exact g,?_,?_⟩
    · rw [r];exact sum_small l
    rw [r,opow_add,f,span_succ];exact congrArg (· * _) (slim_fixed (n+2))

def lengthWord (n d m : ℕ) := match d with
  | 0 => (step m).val.val
  | i+1 => powerB (slim n).val.val (exponent n m i)

theorem length_ready (n d m : ℕ) : ∃ y : Cut, y.val.val = lengthWord (n+2) d m ∧
    R y = span (n+2) d (R (step m)) := by
  cases d with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ d =>
    obtain ⟨x,e,l,f⟩ := exp_ready n m d
    have a := epsilonAbove_lt (A (n+2))
    have p := epsilonAbove_fixed (A (n+2))
    obtain ⟨y,g,r,_⟩ := R5ZFan.attach ((R5ZFan.strong (slim (n+2))).mpr (.inr (slim_fixed _)))
      (l.trans (mul_small p a (omega_small p)))
    exact ⟨y,by rw [lengthWord,←e];exact g.symm,by rw [r,f];rfl⟩

def upperWord (n d m : ℕ) := plus (post n m).val.val (lengthWord n d m)

theorem upper_ready (n d m : ℕ) : ∃ y : Cut, y.val.val = upperWord (n+2) d m ∧
    R y = R (post (n+2) m) + span (n+2) d (R (step m)) := by
  obtain ⟨x,e,r⟩ := length_ready n d m
  obtain ⟨z,h⟩ := R5Global.Ordinary.clean_room (a:=by exact (dense (n+2) (m+2)).1)
  have q := (r.trans_lt (base_lt _ _ _)).trans_le (post_inc _ |>.monotone (Nat.zero_le m))
  obtain ⟨t,u,v⟩ := h.add (c:=x) ((q.trans_le (Ordinal.le_mul_left _ omega0_pos)).trans_eq h.rank.symm)
  exact ⟨t,by rw [upperWord,←e];exact u,by rw [v,r];rfl⟩

def top (n d m : ℕ) := (upper_ready n d m).choose

theorem top_rank (n d m : ℕ) : R (top n d m) =
    R (post (n+2) m) + span (n+2) d (R (step m)) := (upper_ready n d m).choose_spec.2

theorem top_lt (n d m : ℕ) : R (top n d m) < R (post (n+2) (m+1)) := by
  rw [top_rank]
  exact add_small (post_fixed _ _) (post_inc _ (Nat.lt_succ_self _))
    ((base_lt _ _ _).trans (post_inc _ (Nat.succ_pos _)))

theorem top_gt (n d m : ℕ) : R (post (n+2) m) < R (top n d m) := by
  rw [top_rank,formula]
  exact lt_add_of_pos_right _ (mul_pos (pow_pos (pos _) _) (omega0_pos.trans (omega_small (step_fixed _))))

theorem top_ext (n d m : ℕ) : Ext (n+2) (top n d m) := interval.mpr
  ⟨((post_lower _ _).trans (top_gt _ _ _)).le,(top_lt _ _ _).trans (post_upper _ _)⟩
end
end R5ZSelfWide
