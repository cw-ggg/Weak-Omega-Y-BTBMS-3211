import R5ZGate
/-! §10.3 试写片的列内首截。任意共同前缀确定有效父，本层不要求路径 B。 -/
set_option autoImplicit false
namespace R5Z.Guard
open BTBMS.Scan
variable {α : Type} [LinearOrder α]

abbrev Fee (α : Type) := ℕ ×ₗ α
abbrev Fees (α : Type) := List (Fee α)

def fee (p : ℕ) (x : α) := toLex (p,x)

structure Gate (α : Type) [LinearOrder α] where
  initial : List α
  lo : α
  hi : α
  active : BT.Row α → ℕ → Bool
  regular : Noninc (initial ++ [hi])

namespace Gate
variable (g : Gate α)

def test (c : BT.Row α) (u : Fee α) : Bool :=
  g.active c (ofLex u).1 && decide (BT.amount c < g.initial ++ [g.lo] ∧
    g.initial ++ [g.lo] ≤ BT.amount (c ++ [ofLex u]) ∧
    BT.amount (c ++ [ofLex u]) ≤ g.initial ++ [g.hi])

def down (u : Fee α) := fee (ofLex u).1 g.lo

def row (c : BT.Row α) (l : Fees α) : Fees α :=
  l.foldr (fun u (f : BT.Row α → Fees α) e =>
    if g.test e u then [g.down u] else u :: f (e ++ [ofLex u])) (fun _ => []) c

variable {g} {c : BT.Row α} {u v : Fee α} {l m : Fees α}

theorem at_slot : g.test c u = true ↔
    g.active c (ofLex u).1 = true ∧ Window (BT.amount c) g.initial g.lo g.hi ∧
    g.lo ≤ (ofLex u).2 ∧ (ofLex u).2 ≤ g.hi := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right' (slot c (ofLex u).1 g.regular)

theorem lower (a : g.test c u = true) : g.down u ≤ u :=
  Prod.Lex.le_iff.mpr (.inr ⟨rfl,(at_slot.mp a).2.2.1⟩)

theorem stays (a : g.test c u = true) : g.test c (g.down u) = true := by
  obtain ⟨b,w,x,y⟩ := at_slot.mp a
  exact at_slot.mpr ⟨b,w,le_rfl,x.trans y⟩

theorem down_down (g : Gate α) (u : Fee α) : g.down (g.down u) = g.down u := rfl

theorem compare_hit (lt : u < v) (a : g.test c v = true) :
    u < g.down v ∨ g.test c u = true ∧ g.down u = g.down v := by
  obtain ⟨b,w,_,y⟩ := at_slot.mp a
  rcases Prod.Lex.lt_iff.mp lt with r|⟨e,s⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inl r))
  rcases lt_or_ge (ofLex u).2 g.lo with r|r
  · exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨e,r⟩))
  exact .inr ⟨at_slot.mpr ⟨by rw [e];exact b,w,r,s.le.trans y⟩,by rw [down,down,e]⟩

theorem cons (g : Gate α) (c : BT.Row α) (u : Fee α) (l : Fees α) :
    g.row c (u :: l) = if g.test c u then [g.down u] else u :: g.row (c ++ [ofLex u]) l := rfl

theorem empty_le (l : Fees α) : [] ≤ l := by
  cases l with
  | nil => exact le_rfl
  | cons => exact le_of_lt (List.Lex.nil)

theorem contract (g : Gate α) (c : BT.Row α) (l : Fees α) : g.row c l ≤ l := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [cons]
    split
    · next a =>
      rw [OY.consLe]
      rcases (lower a).eq_or_lt with e|e
      · exact .inr ⟨e,empty_le _⟩
      exact .inl e
    exact OY.consLe.mpr (.inr ⟨rfl,ih _⟩)

theorem fixed (g : Gate α) (c : BT.Row α) (l : Fees α) : g.row c (g.row c l) = g.row c l := by
  induction l generalizing c with
  | nil => rfl
  | cons u l ih =>
    rw [cons]
    split
    · next a => rw [cons,if_pos (stays a),down_down]
    next a => rw [cons,if_neg a,ih]

theorem strict_head (g : Gate α) (c : BT.Row α) (lt : u < v) (l m : Fees α) :
    g.row c (u :: l) ≤ g.row c (v :: m) := by
  rw [cons g c v]
  split
  · next a =>
    rcases compare_hit lt a with r|⟨b,e⟩
    · exact (g.contract c _).trans (OY.consLe.mpr (.inl r))
    rw [cons,if_pos b,e]
  exact (g.contract c _).trans (OY.consLe.mpr (.inl lt))

theorem mono (g : Gate α) (c : BT.Row α) : Monotone (g.row c) := by
  intro l m a
  induction l generalizing c m with
  | nil => exact empty_le _
  | cons u l ih =>
    cases m with
    | nil => exact ((show ([] : Fees α) < u :: l from List.Lex.nil).not_ge a).elim
    | cons v m =>
      rcases OY.consLe.mp a with r|⟨rfl,e⟩
      · exact g.strict_head c r l m
      rw [cons,cons]
      split
      · exact le_rfl
      exact OY.consLe.mpr (.inr ⟨rfl,ih _ e⟩)

/-- (10.4) 右侧先放宽到完整材料，再在共同入口恢复首截。 -/
theorem restore (e : g.row c l ≤ m) : g.row c l ≤ g.row c m := by
  have h := g.mono c e
  rw [g.fixed] at h
  exact h

/-- 保护口上的升一片若未触界，不能跨过已有的截口上界。 -/
theorem impossible {t : Fees α} (e : g.row c l ≤ m) (fixed : g.row c t = t)
    (up : m < t) (copy : t ≤ l) : False := by
  have h := g.mono c copy
  rw [fixed] at h
  exact up.not_ge (h.trans e)

end Gate
end R5Z.Guard
