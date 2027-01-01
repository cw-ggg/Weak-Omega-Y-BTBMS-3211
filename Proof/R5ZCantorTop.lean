import R5ZCantorPlus
/-! Maximum leaf and removal of the first term in thin(). -/
set_option autoImplicit false
namespace R5Z.Cantor
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type} {r : α → Ordinal.{0}} {a e t : Form α}

noncomputable def first : Form α → Option α :=
  Form.rec (motive:=fun _ => Option α) none some (fun _ _ x _ => x)

def leadingStep (prev : Form α → Option α) : Form α → Option α
  | zero => none
  | atom x => some x
  | more e _ => prev e

def topAt : ℕ → Form α → Option α :=
  Nat.rec (motive:=fun _ => Form α → Option α) (fun _ => none) (fun _ => leadingStep)

def top (a : Sized α) := topAt a.budget a.term

theorem top_eq {n : ℕ} (w : depth a ≤ n) : topAt n a = first a := by
  induction n generalizing a with
  | zero => exact ((depth_pos a).not_ge w).elim
  | succ n ih =>
    cases a with
    | zero | atom => rfl
    | more e t =>
      change max (depth e) (depth t) + 1 ≤ n+1 at w
      exact ih (show depth e ≤ n by omega)

theorem first_mem {x : α} (h : first a = some x) : x ∈ leaves a := by
  induction a with
  | zero => contradiction
  | atom z => exact List.mem_singleton.mpr (Option.some.inj h).symm
  | more e t ih _ => exact List.mem_append_left _ (ih h)

theorem Normal.find (h : Normal r a) {k : Ordinal.{0}} (fixed : ω ^ k = k) (l : k ≤ val r a) :
    ∃ y, first a = some y ∧ k ≤ r y := by
  induction h with
  | empty => exact ((opow_pos k omega0_pos).not_ge (fixed.trans_le l)).elim
  | leaf => exact ⟨_,rfl,l⟩
  | @add e t p q b u ie _ =>
    apply ie
    by_contra! lt
    have le := (Normal.add p q b u).under k (by
      intro x m
      rcases List.mem_cons.mp m with rfl|j
      · exact lt
      exact (b x j).trans_lt lt)
    exact (le.trans_eq fixed).not_ge l

theorem greatest {x : α} (h : Normal r a) (m : x ∈ leaves a) :
    ∃ y, first a = some y ∧ r x ≤ r y :=
  h.find (supported h x m).1 (supported h x m).2

def strip : Form α → Form α
  | atom _ => zero
  | more (atom _) t => t
  | u => u

theorem strip_depth (a : Form α) : depth (strip a) ≤ depth a := by
  cases a with
  | zero | atom => exact le_rfl
  | more e t =>
    cases e with
    | zero | more => exact le_rfl
    | atom => exact (le_max_right _ _).trans (Nat.le_succ _)

def offset (a : Sized α) : Sized α := ⟨strip a.term,a.budget,(strip_depth _).trans a.bound⟩

noncomputable def price (r : α → Ordinal.{0}) (a : Form α) := ((first a).map r).getD 0

theorem price_le (h : Normal r a) : price r a ≤ val r a := by
  unfold price
  cases z : first a with
  | none => exact zero_le
  | some x => exact (supported h x (first_mem z)).2

theorem divide (h : Normal r a) : Normal r (strip a) ∧
    price r a + val r (strip a) = val r a := by
  cases h with
  | empty => exact ⟨.empty,zero_add _⟩
  | leaf w => exact ⟨.empty,add_zero _⟩
  | @add e t p q b u =>
    have full := Normal.add p q b u
    have z : price r (more e t) = price r e := rfl
    rw [z,val_more]
    by_cases m : ∃ x, e = atom x
    · obtain ⟨x,rfl⟩ := m
      cases p with
      | leaf w => exact ⟨q,congrArg (· + val r t) w.symm⟩
    push Not at m
    have v : strip (more e t) = more e t := by cases e <;> first | rfl | exact (m _ rfl).elim
    have small := (price_le p).trans_lt (p.rise m)
    rw [v,val_more,← add_assoc,add_omega0_opow small]
    exact ⟨full,rfl⟩

/-- A bound below any larger epsilon follows from the entire support. -/
theorem below_next (h : Normal r a) {k : Ordinal.{0}} (f : ω ^ k = k) (l : price r a < k) :
    val r a < k := by
  by_contra! u
  obtain ⟨x,v,w⟩ := h.find f u
  rw [price,v] at l
  exact w.not_gt l

end R5Z.Cantor
