import R5ZFeeAdvance
/-! 对转往早父的全部实行，按旧发出者、真实末款和末高预支读实费。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Fee
open OY OY.Projection OY.Physical
open OmegaY.Normalization.Scale
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {h H : Addr}
    {x y i q m j n : ℕ} {ok : Addr → Prop} {X Y : List ℕ} {R : Receipts α}

/-- 筛子为上集时，最后一条保留行就是真最高行。 -/
theorem trace_last (v : Trace (col A x) x ok [i])
    (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) :
    ∃ h, pick A i ok = some h ∧ ok h ∧ Failure.LastPaid A x i h := by
  cases v with
  | @cons _ _ h _ a b =>
    cases b with
    | nil e =>
      exact ⟨h,head_pick (A.fits _) a,a.allow,(a.first (A.fits _) le_rfl).1,
        fun ⦃_ _⦄ t => le_of_not_gt fun l => e (Table.lt t) ⟨up a.allow l.le,l⟩ t⟩

namespace Receipts

noncomputable def paid (R : Receipts α) (A : Table) (x : ℕ) (ok : Addr → Prop) : List ℕ → List (Slot α)
  | [] => []
  | i :: X => match pick A i ok with
    | none => []
    | some h => if X = [] then R.final A x i h else
      credit [mark i (R.nominal A x i h)] (paid R A x (fun g => ok g ∧ h < g) X)

theorem paid_last (R : Receipts α) (s : pick A i ok = some h) (x : ℕ) :
    R.paid A x ok [i] = R.final A x i h := by rw [paid,s];simp

theorem paid_step (R : Receipts α) (s : pick A i ok = some h) (ne : X ≠ []) (x : ℕ) :
    R.paid A x ok (i::X) = credit [mark i (R.nominal A x i h)]
      (R.paid A x (fun g => ok g ∧ h < g) X) := by rw [paid,s];simp [ne]

/-- 在共同早入口上生成 physical 需要的定价证书。没有假定一列的末笔收足。 -/
theorem priced (d : R.Siblings A) (c : R.ValidAt A x ok) (b : Inside A q x)
    (v : Trace (col A x) x ok X) (early : ∀ i ∈ X, i < q)
    (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) :
    Pricing A (R.nominal A q) ok X (R.paid A x ok X) := by
  induction X generalizing ok with
  | nil => exact .empty
  | cons i X ih =>
    obtain ⟨l,t⟩ := List.forall_mem_cons.mp early
    by_cases e : X = []
    · subst X
      obtain ⟨h,s,o,p⟩ := trace_last v up
      rw [paid_last _ s,final]
      split
      next z =>
        apply low_last s
        rw [← R.toSheet.nominal_eq (Table.loc p.paid.1) l b,Sheet.nominal,if_pos z]
        exact Sheet.settle_le d _ _
      next z =>
        have r := c p o (Nat.pos_of_ne_zero z)
        refine .last s (Advance.due_ne _ (R.pos x) r _) ?_
        rw [Sheet.nominal,if_neg z]
        exact Advance.due_le _ (R.pos x) r _
    cases v with
    | cons a u =>
      have s := head_pick (A.fits _) a
      rw [paid_step _ s e,R.toSheet.nominal_eq (Table.loc a.bit) l b]
      exact .step s (ih (fun ⦃_ _⦄ p t => c p t.1) u t
        (fun ⦃_ _⦄ w z => ⟨up w.1 z,w.2.trans_le z⟩))

theorem starts (d : R.Siblings A) (c : R.ValidAt A x ok) (b : Inside A q x)
    (v : Trace (col A x) x ok (i::X)) (early : ∀ j ∈ i::X, j < q)
    (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) :
    Starts i (R.paid A x ok (i::X)) := (priced d c b v early up).starts (A.fits x) v

theorem early_gross (c : R.Accepted A) (v : Trace (col A x) x ok X)
    (l : ∀ i ∈ X, i < q) : Early (R.name q) (gross A (R.nominal A q) ok X) := by
  induction v with
  | nil => exact fun _ t => False.elim (List.not_mem_nil t)
  | cons a _ ih =>
    rw [gross_cons (A.fits _) a]
    obtain ⟨z,k⟩ := List.forall_mem_cons.mp l
    intro u t
    rcases credit_mem t with y|y
    · obtain rfl := List.mem_singleton.mp y
      exact Sheet.nominal_early c (Table.loc a.bit) z _
    exact ih k _ y

/-- 完整早件全不触界。因此旧方即使在更早名上截断，也不越自身整价。 -/
theorem cut_upper (a : R.Accepted A) (d : R.Siblings A) (c : R.ValidAt A x ok)
    (b : Inside A q x) (v : Trace (col A x) x ok X) (early : ∀ i ∈ X, i < q)
    (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) :
    cutTail (R.name q) (R.paid A x ok X) ≤ gross A (R.nominal A q) ok X := by
  have e := early_fixed (early_gross a v early)
  exact (cutTail_mono _ (priced d c b v early up).upper).trans_eq e

/-- (10.6) 的严格早差支。两侧都取整表上的实际末笔，允许新侧截止更晚。 -/
theorem strict_turn (a : R.Accepted A) (d : R.Siblings A)
    (c : R.ValidAt A x ok) (c' : R.ValidAt A y ok) (b : Inside A q x) (b' : Inside A q y)
    (v : Trace (col A x) x ok X) (v' : Trace (col A y) y ok Y)
    (l : ∀ i ∈ X, i < q) (l' : ∀ i ∈ Y, i < q)
    (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) (e : X < Y) (J : α) :
    cutTail (R.name q) (R.paid A x ok X) < cutTail J (R.paid A y ok Y) := by
  have u := v.widen (le_max_left x y) (fun ⦃_ _⦄ _ z => Table.lt z)
  have w := v'.widen (le_max_right x y) (fun ⦃_ _⦄ _ z => Table.lt z)
  exact (cut_upper a d c b v l up).trans_lt
    ((gross_below (A.fits x) (A.fits y) u w (priced d c' b' v' l' up) e).trans_le
      (cutTail_ge J _))

end Receipts
end
end R5Z.Fee
