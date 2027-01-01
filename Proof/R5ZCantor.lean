import R5ZChargeOrd
/-! Outer arithmetic in arithmetic.hpp. We store the vector of powers as a spine.
A single leaf is its own one-term expansion. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type}

inductive Form (α : Type) where
  | zero
  | atom (letter : α)
  | more (exponent tail : Form α)

open Form

def put : Form α → Form α → Form α
  | atom x, zero => atom x
  | e, t => more e t

def number (terms : List (Form α)) := terms.foldr put zero

noncomputable def parts : Form α → List (Form α) :=
  Form.rec (motive := fun _ => List (Form α)) [] (fun x => [atom x]) (fun e _ _ t => e :: t)

@[simp] theorem parts_put (e t : Form α) : parts (put e t) = e :: parts t := by
  cases e <;> cases t <;> rfl

@[simp] theorem parts_number (terms : List (Form α)) : parts (number terms) = terms := by
  induction terms with
  | nil => rfl
  | cons e es ih => exact (parts_put e (number es)).trans (congrArg (List.cons e) ih)

@[simp] theorem single_atom (a : α) : number [atom a] = atom a := rfl

theorem number_many (a b : Form α) (es : List (Form α)) :
    number (a::b::es) = more a (number (b::es)) := by
  change put a (put b (number es)) = more a (put b (number es))
  cases a <;> cases b <;> cases number es <;> rfl

noncomputable def val (r : α → Ordinal.{0}) : Form α → Ordinal.{0} :=
  Form.rec (motive := fun _ => Ordinal.{0}) 0 r (fun _ _ a b => ω ^ a + b)

variable {r : α → Ordinal.{0}} {a b e t : Form α}

@[simp] theorem val_zero (r : α → Ordinal.{0}) : val r zero = 0 := rfl
@[simp] theorem val_atom (r : α → Ordinal.{0}) (x : α) : val r (atom x) = r x := rfl
@[simp] theorem val_more (r : α → Ordinal.{0}) (a b : Form α) :
    val r (more a b) = ω ^ val r a + val r b := rfl

inductive Normal (r : α → Ordinal.{0}) : Form α → Prop where
  | empty : Normal r zero
  | leaf {x : α} (fix : ω ^ r x = r x) : Normal r (atom x)
  | add {e t : Form α} (head : Normal r e) (tail : Normal r t)
      (bound : ∀ u ∈ parts t, val r u ≤ val r e)
      (kept : ∀ x, e = atom x → t ≠ zero) : Normal r (more e t)

theorem Normal.positive (h : Normal r a) (nz : a ≠ zero) : 0 < val r a := by
  cases h with
  | empty => contradiction
  | leaf f => exact (opow_pos _ omega0_pos).trans_eq f
  | add => exact (opow_pos _ omega0_pos).trans_le le_self_add

theorem Normal.under (h : Normal r a) (k : Ordinal.{0})
    (l : ∀ u ∈ parts a, val r u < k) : val r a < ω ^ k := by
  induction h with
  | empty => exact opow_pos _ omega0_pos
  | leaf f => exact ((l _ (List.mem_singleton_self _)).trans_le (right_le_opow k one_lt_omega0))
  | @add e t _ _ _ _ _ it =>
    exact isPrincipal_add_omega0_opow _
      ((isNormal_opow one_lt_omega0).strictMono (l e List.mem_cons_self))
      (it (fun u hu => l _ (List.mem_cons_of_mem _ hu)))

theorem Normal.rise (h : Normal r a) : (∀ x, a ≠ atom x) → val r a < ω ^ val r a := by
  induction h with
  | empty => intro;exact opow_pos _ omega0_pos
  | leaf => intro bad;exact (bad _ rfl).elim
  | @add e t h g b q ih _ =>
    intro _
    have u : val r e < val r (more e t) := by
      rw [val_more]
      by_cases z : t = zero
      · rw [z,val_zero,add_zero]
        exact ih (fun x p => q x p z)
      exact (right_le_opow _ one_lt_omega0).trans_lt (lt_add_of_pos_right _ (g.positive z))
    apply Normal.under (.add h g b q)
    intro x hx
    change x ∈ e :: parts t at hx
    rcases List.mem_cons.mp hx with eq|m
    · exact eq ▸ u
    exact (b _ m).trans_lt u

theorem Normal.fixed (h : Normal r a) : ω ^ val r a = val r a ↔ ∃ x, a = atom x := by
  constructor
  · intro f
    by_contra! z
    exact (h.rise z).ne f.symm
  · rintro ⟨x,rfl⟩
    cases h with | leaf f => exact f

theorem Normal.fold (h : Normal r e) (g : Normal r t)
    (b : ∀ u ∈ parts t, val r u ≤ val r e) : Normal r (put e t) := by
  cases e <;> cases t <;> first | exact h | exact .add h g b (by simp)

theorem Normal.put_val (h : Normal r e) (t : Form α) :
    val r (put e t) = ω ^ val r e + val r t := by
  unfold put
  split
  · cases h with | leaf f => simp only [val_zero,val_atom,f,add_zero]
  · rfl

theorem Normal.rebuild (h : Normal r a) : number (parts a) = a := by
  induction h with
  | empty | leaf => rfl
  | @add e t _ _ _ q _ it =>
    change put e (number (parts t)) = _
    rw [it]
    cases e <;> cases t <;> first | rfl | exact (q _ rfl rfl).elim

end R5Z.Cantor
