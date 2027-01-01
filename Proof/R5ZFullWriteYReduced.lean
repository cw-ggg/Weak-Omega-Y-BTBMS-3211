import R5ZFullWriteYChain
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFullWriteY.Reduced
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key leaf unit base add difference)
open OmegaY.Normalization.Scale Table

def D := leaf 1 0
def I := leaf 0 1

theorem top_lt (j : ℕ) : top 0 j < D := Prod.Lex.lt_iff.mpr (.inl Nat.zero_lt_one)
theorem low_lt (j : ℕ) : I < top 0 j :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Prod.Lex.lt_iff.mpr (.inl Nat.zero_lt_one)⟩)

theorem erased (r : Fees) (a : Key) (t : a < D) :
    add (add r [a]) [D] = add r [D] := by
  induction r using List.reverseRecOn with
  | nil => simp [add,t]
  | append_singleton xs b ih =>
    by_cases h : b < a
    · simpa [add,h,h.trans t] using ih
    simp [add,h,t]

/-- 任意多个此前登记的同组低款都由本次正费抹掉。 -/
theorem erase_block (r xs : Fees) (h : ∀ a ∈ xs, a < D) :
    add (xs.foldl (fun t a => add t [a]) r) [D] = add r [D] := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih _ (fun _ m => h _ (.tail _ m)),erased r a (h _ List.mem_cons_self)]

theorem full (j : ℕ) : add [top 0 j] [D] = [D] := by simp [add,top_lt]

theorem strip (x : Key) (xs : Fees) : difference [x] (x::xs) = xs := by
  simp [difference]

/-- 整次付清后从目标删掉公共前缀。每轮均须仍有后费，故只能走 post。 -/
def consume (j : ℕ) (next : Fees → Option Fees) (xs : Fees) : Option Fees := do
    let cap := add [top 0 j] [D]
    guard (cap < xs)
    guard (xs.take 1 = cap)
    next (difference cap xs)

def inheritFees (j : ℕ) : ℕ → Fees → Option Fees :=
  Nat.rec (motive := fun _ => Fees → Option Fees) some (fun _ => consume j)

theorem inherit_step (j k : ℕ) : inheritFees j (k+1) = consume j (inheritFees j k) := rfl

theorem inherited (j k : ℕ) (a : Key) :
    inheritFees j k (List.replicate k D ++ [a]) = some [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : [D] < D :: (List.replicate k D ++ [a]) :=
      List.cons_lt_cons_iff.mpr (.inr ⟨rfl,by cases k <;> simp only [List.replicate_succ,List.cons_append,List.replicate_zero,List.nil_append] <;> exact List.Lex.nil⟩)
    simp only [List.replicate_succ,List.cons_append,inherit_step,consume,full,h,strip]
    exact ih

/-- 去掉整次前缀后的自由组。只收一次的饱和组或私段空的末组。 -/
def free (j : ℕ) (a : Key) (child : Bool) : Option Symbol := do
  let q := j+2
  let g : Group := ⟨q,j+1,j,q,[],add base [a]⟩
  let (s,d) ← lowPay g {} (bare q 0) none
  guard (d = 1)
  let t ← positive g (bare q 0) d s 0
  guard (t.total = g.target)
  if child then
    guard (a = D)
    return [entry q t.last]
  guard (a = I)
  let node ← lastLow (q+1) q {t with grants := [entry q t.last]} []
  let [row] := node.columns | none
  return row

theorem can_pay (j : ℕ) : unit < top 0 j := (R5ZStableLineY.unit_pos 0 0).trans (low_lt j)

theorem principal (j : ℕ) : secondRow < bare (j+2) 0 := Addr.tip_left _ (by omega) _ _

open R5ZStableLineY (reduce_base diff_base)
theorem private_end (j : ℕ) : free j I false = some (own j) := by
  have e : unit < I := R5ZStableLineY.unit_pos 0 0
  have lt : [I] < [top 0 j] := List.cons_lt_cons_iff.mpr (.inl (low_lt _))
  simp only [free,lowPay,principal,↓reduceIte,reduce_base e,diff_base e,List.head?_cons,
    Option.bind_eq_bind,Option.bind_some,show exponent I = 0 from rfl,show pureFee I = false from rfl,
    Bool.false_eq_true,Option.getD_none,min_self,show 0+1 ≠ 0 by decide,reduce_base (can_pay j),lt,
    show [I].take 1 = [I] from rfl]
  simp [save,principal,guard,positive,reduce_base e]
  simp [lastLow,guard,grant,entry,e.ne.symm,show (bare (j+2) 0).q = j+2 from rfl,show pureFee I = false from rfl]
  rfl

theorem saturated_end (j : ℕ) : free j D true = some (own j) := by
  have e : unit < D := (can_pay j).trans (top_lt j)
  have lt : ¬ [D] < [top 0 j] := (List.cons_lt_cons_iff.mpr (.inl (top_lt j)) : [top 0 j] < [D]).not_gt
  simp only [free,lowPay,principal,↓reduceIte,reduce_base e,diff_base e,List.head?_cons,
    Option.bind_eq_bind,Option.bind_some,show exponent D = 1 from rfl,show pureFee D = true from rfl,
    Option.getD_none,min_self,show 1+0 ≠ 0 by decide,reduce_base (can_pay j),lt]
  have high : highEvent 1 (bare (j+2) 0) = bare (j+2) 1 := by rfl
  have ne := (top_lt j).ne
  have order : bare (j+2) 0 < bare (j+2) 1 := Addr.tip_right _ _ Nat.zero_lt_one
  simp [save,principal,guard,positive,reduce_base (can_pay j),high,ne,order.not_ge,order,show leaf 1 0 = D from rfl,full,difference,own]

/-- 保持相同父号的整次前缀，再加一个明确的强首件，严格超过隐式承载界。 -/
theorem carrier (k j : ℕ) (tail : Fees) : List.replicate k D ++ [top 0 j] <
    List.replicate (k+1) D ++ tail := by
  rw [List.replicate_succ']
  induction k with
  | zero => exact List.cons_lt_cons_iff.mpr (.inl (top_lt j))
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,List.cons_append]
    exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

/-- holder.before 仍有正的偶头低价，末件 I 不会把它抹掉。 -/
theorem no_reuse (k j n : ℕ) :
    add (List.replicate k D ++ [top 0 j]) [I] ≠ List.replicate n D ++ [I] := by
  have ne : top 0 j ≠ D := (top_lt j).ne
  have h : add (List.replicate k D ++ [top 0 j]) [I] =
      (List.replicate k D ++ [top 0 j]) ++ [I] := by simp [add,(low_lt j).not_gt]
  rw [h]
  intro v
  have m := List.append_cancel_right v
  have u : top 0 j ∈ List.replicate n D := by rw [←m];simp
  exact ne (List.mem_replicate.mp u).2
end R5ZFullWriteY.Reduced
