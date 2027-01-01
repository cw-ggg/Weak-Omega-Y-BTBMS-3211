import R5ZBTLedger
import R5ZOYFees
/-! 两个局部算法的累计接口。原生 BT 前槽按实序归约，Y 的右加给出同一结果。 -/
set_option autoImplicit false
namespace R5Z.Guard
open BTBMS.Scan R5Z.OY
variable {α : Type} [LinearOrder α] {a x : α} {P D : List α}

def add (l : List α) (x : α) := (l.reverse.dropWhile (fun a => decide (a < x))).reverse ++ [x]

theorem add_eq (l : List α) (x : α) : nu (l ++ [x]) = add (nu l) x := by
  rw [nu,List.foldl_append]; rfl

theorem all_lt {l : List α} (h : ∀ a ∈ l, a < x) :
    l.dropWhile (fun a => decide (a < x)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.dropWhile_cons,if_pos (decide_eq_true (h a (by simp)))]
    exact ih (fun i m => h i (by simp [m]))

theorem add_credit (d : Desc D) (x : α) : add D x = credit D [x] := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    rw [credit]
    split
    · next lt =>
      have b : ∀ i ∈ (a :: D).reverse, i < x := by
        intro i m
        rw [List.mem_reverse,List.mem_cons] at m
        rcases m with rfl|m
        · exact lt
        exact (d.le m).trans_lt lt
      rw [add,all_lt b]; rfl
    next ge =>
      rw [← ih d.tail,add,add,List.reverse_cons,List.dropWhile_append]
      split
      · next e =>
        rw [List.isEmpty_iff.mp e]
        simp [ge]
      simp

theorem nu_credit (P : List α) (x : α) : nu (P ++ [x]) = credit (nu P) [x] := by
  rw [add_eq,add_credit (nu_noninc P)]

theorem recover (c : BT.Row α) (p : ℕ) (x : α) :
    debit (BT.amount c) (BT.amount (c ++ [(p,x)])) = [x] := by
  rw [BT.amount,BT.amount,BT.keys_append]
  change debit _ (nu (BT.keys c ++ [x])) = _
  rw [nu_credit,debit_credit]

theorem nu_cons (a : α) (P : List α) : nu (a :: P) = credit [a] (nu P) := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    rw [← List.cons_append,nu_credit,nu_credit,ih]
    have d : Desc (nu P) := nu_noninc _
    generalize nu P = D at *
    cases D with
    | nil => rfl
    | cons b D =>
      by_cases ab : a < b
      · by_cases bx : b < x
        · simp [credit,ab,bx,ab.trans bx]
        simp [credit,ab,bx]
      by_cases bx : b < x
      · simp [credit,ab,bx]
      have ax : ¬ a < x := ((le_of_not_gt bx).trans (le_of_not_gt ab)).not_gt
      simp [credit,ab,bx,ax]

theorem nu_reduce (P : List α) : nu P = reduce P := by
  induction P with
  | nil => rfl
  | cons a P ih => rw [nu_cons,ih];rfl

theorem amount_reduce (c : BT.Row α) : BT.amount c = reduce (BT.keys c) := nu_reduce _

theorem amount_append (c v : BT.Row α) :
    BT.amount (c ++ v) = credit (BT.amount c) (BT.amount v) := by
  rw [BT.amount,BT.keys_append,← nu_append_nu,nu_reduce,reduce_append (nu_noninc _),← nu_reduce]
  rfl

theorem amount_removed (c v : BT.Row α) :
    debit (BT.amount c) (BT.amount (c ++ v)) = BT.amount v := by
  rw [amount_append,debit_credit]

end R5Z.Guard
