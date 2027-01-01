import R5ZFullTowerPacketFees
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

/-- 同父且严格较小才弹。对空价，此谓词恒假。 -/
def trim (x : ℕ × Forest) (c : Column) : Column :=
  (c.reverse.dropWhile (fun y => decide (y.1 = x.1 ∧ y.2 < x.2))).reverse

def push (c : Column) (x : ℕ × Forest) := trim x c ++ [x]

inductive StackRun : Column → Column → Column → Prop where
  | nil {c} : StackRun c [] c
  | cons {a b c e t} : Prune e.1 e.2 a b → StackRun (b ++ [e]) t c → StackRun a (e::t) c

variable {a b c u v : Column} {x : ℕ × Forest} {i j : ℕ}

theorem trim_eq (p : Prune x.1 x.2 a b) : trim x a = b := by
  induction p with
  | @stop a h =>
    rw [trim]
    generalize hv : a.reverse = v
    have e : v.reverse = a := by rw [←hv,List.reverse_reverse]
    cases v with
    | nil => exact e
    | cons y ys =>
      have n := h y (by rw [List.getLast?_eq_head?_reverse,hv];rfl)
      unfold Smaller at n
      rw [List.dropWhile_cons,if_neg (show decide (y.1 = x.1 ∧ y.2 < x.2) ≠ true from fun g => n (of_decide_eq_true g))];exact e
  | pop t _ ih =>
    unfold Smaller at t
    rw [trim,List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons,
      if_pos (decide_eq_true t)]
    exact ih

theorem stack_eval (h : StackRun a u c) : u.foldl push a = c := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [List.foldl_cons,push,trim_eq p];exact ih

theorem stack_append (h : StackRun a u b) (g : StackRun b c v) : StackRun a (u ++ c) v := by
  induction h with
  | nil => exact g
  | cons p _ ih => exact .cons p (ih g)

theorem cheaper (i : ℕ) : (slot i).2 < (pair i).2 := by
  change forest [bar (i+1) 1] < forest [bar (i+1) 2]
  rw [forest,forest,Phys.board_lt]
  exact List.Lex.rel (List.Lex.cons List.Lex.nil)

theorem first_pop (i : ℕ) : Prune (pair i).1 (pair i).2 (bar i 2) [] := by
  have h : Tree.empty < (pair i).2 := Forest.empty_lt (by simp [pair,Tree.empty])
  exact .pop (a:=[(i,Tree.empty)]) ⟨rfl,h⟩ (.pop (a:=[]) ⟨rfl,h⟩ (.stop (by simp)))

abbrev capAux (i j : ℕ) := List.replicate (j+1) (pair i)

theorem keep (h : x.2 ≤ (pair i).2) (j : ℕ) : Prune x.1 x.2 (capAux i j) (capAux i j) := by
  apply Prune.stop
  intro y e s
  have m := List.mem_of_getLast? e
  rw [(List.mem_replicate.mp m).2] at s
  exact h.not_gt s.2

theorem stack_cap (i j : ℕ) : StackRun (bar i 2) (capAux i j) (capAux i j) := by
  induction j with
  | zero => exact .cons (first_pop i) .nil
  | succ j ih =>
    rw [show capAux i (j+1) = capAux i j ++ [pair i] from List.replicate_succ']
    exact stack_append ih (.cons (keep le_rfl _) .nil)

theorem stack_row (h : 0 < i) : StackRun (bar i 2) (row i (i-1) true) (row i (i-1) true) := by
  rw [row_end h];cases i with
  | zero => contradiction
  | succ i => exact stack_append (stack_cap _ _) (.cons (keep (cheaper _).le _) .nil)

end R5ZFullTowerPacket
