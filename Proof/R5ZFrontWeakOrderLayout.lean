import R5ZFrontWeakOrderTree

/-! 块内的重复整数与下一根的局部界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFrontWeakOrder
open R5ZStableScanY R5ZStableLineY R5ZTipOrder
open R5ZTipOrder.Y (weak)
open R5ZZoneYRun (Stop)
variable {w u : List ℕ} {l t : List YTree}

def digits (d n : ℕ) := (d+8) :: List.replicate n (d+13)

inductive Layout : List ℕ → List YTree → Prop where
  | nil : Layout [] []
  | cons {w : List ℕ} {l : List YTree} (d n : ℕ) : Stop (d+12) w → Layout w l →
      Layout (digits d n ++ w) (node d n :: l)

theorem repeated {d : ℕ} (a : Stop (d+12) w) (b : Stop (d+12) u) (n m : ℕ) :
    ((List.replicate n (d+13) ++ w < List.replicate m (d+13) ++ u) ↔
      n < m ∨ n = m ∧ w < u) ∧
    ((List.replicate n (d+13) ++ w = List.replicate m (d+13) ++ u) ↔ n = m ∧ w = u) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      cases w with
      | nil => simp [List.replicate_succ]
      | cons k w =>
        have h : k < d+13 := Nat.lt_succ_of_le (a k rfl)
        simp [List.replicate_succ,List.cons_lt_cons_iff,h,h.ne]
  | succ n ih =>
    cases m with
    | zero =>
      cases u with
      | nil => simp
      | cons k u =>
        have h : k < d+13 := Nat.lt_succ_of_le (b k rfl)
        simp [List.replicate_succ,List.cons_lt_cons_iff,h.not_gt,h.ne']
    | succ m => simp [List.replicate_succ,(ih m).1,(ih m).2]

theorem step {d e : ℕ} (n m : ℕ) (a : Stop (d+12) w) (b : Stop (e+12) u)
    (h : Same (· < ·) (forestLT weak) w u l t) :
    Same (· < ·) (forestLT weak) (digits d n ++ w) (digits e m ++ u) (node d n :: l) (node e m :: t) := by
  have r := node_order d n e m
  simp only [Same,digits,List.cons_append,List.cons_lt_cons_iff,List.cons.injEq,forestLT,
    lex_cons,First,r.1,r.2,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
  by_cases eq : d = e
  · subst e
    have k := repeated a b n m
    unfold forestLT at h
    simp [k.1,k.2,h.1,h.2]
  simp [eq]

theorem Layout.same (a : Layout w l) (b : Layout u t) : Same (· < ·) (forestLT weak) w u l t := by
  induction a generalizing u t with
  | nil => cases b <;> simp [Same,forestLT,digits]
  | cons d n p _ ih =>
    cases b with
    | nil => simp [Same,forestLT,digits]
    | cons e m q v => exact step n m p q (ih v)

def Printed (w : List ℕ) (ts : List YTree) := ∃ xs, w = 4 :: xs ∧ Layout xs ts

theorem Printed.same (a : Printed w l) (b : Printed u t) : Same (· < ·) (forestLT weak) w u l t := by
  obtain ⟨xs,rfl,i⟩ := a
  obtain ⟨ys,rfl,j⟩ := b
  simpa [Same,List.cons_lt_cons_iff] using i.same j
end R5ZFrontWeakOrder
