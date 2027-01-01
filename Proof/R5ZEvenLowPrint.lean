import R5ZEvenLowGrid

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZEvenLow
open BM BM.Table TBMSY TBMSY.Machine TBMSY.Band
open TBMS.Native (Expr Column one)

abbrev units := [one,one,one]
theorem valid : Valid units := by simp [units,unit_ok,vnil]
noncomputable abbrev axis := frame valid
noncomputable abbrev H := axis.ht

theorem height : H = 4 := frame_ht valid
theorem enough : 3 ≤ H := by rw [height];decide
theorem atom (r : ℕ) : axis.Atom r := by
  apply (resolved valid).atom
  rcases r with _|_|_|_|r <;> rfl

instance scope : Scope (spanOf units + 1) := ⟨sentry valid⟩

theorem blank (k n : ℕ) : Blank (grid H k n) := by
  intro i
  by_cases z : i = 0
  · subst i;rw [Table.zero]
  rcases le_or_gt i (n+k) with l|l
  · rw [height,cell (by decide) (by omega) l (by decide),edge];split_ifs <;> omega
  exact Table.outside _ l (by rw [height];decide)

abbrev flat (a : ℕ) := Column.snoc .nil a one
abbrev duo (a b : ℕ) := (flat a).snoc b one
abbrev triple (a b c : ℕ) := (duo a b).snoc c one
abbrev digits (n : ℕ) := Expr.ofColumns (.nil :: flat 1 :: duo 2 1 :: triple 3 2 1 :: List.replicate n (duo 4 3))
abbrev parents (n : ℕ) := Expr.ofColumns (.nil :: triple 1 1 1 :: List.replicate n (duo 2 2))

variable {h i n : ℕ}

theorem depth_cell (u : 3 ≤ h) {k : ℕ} (x r : ℕ) (a : 0 < x) (b : x ≤ n+k) (c : 0 < r) :
      (grid h k n).depth x r = if edge k x r = 0 then 0 else
        (grid h k n).depth (edge k x r) r + 1 := by
    rw [←cell u a b c];split
    · exact depth_zero (by assumption)
    exact depth_next (by assumption)

theorem print_at (u : 3 ≤ h) (l : i < n+4) :
    Machine.column units (grid h 4 n) i =
      if i = 0 then .nil else if i = 1 then flat 1 else if i = 2 then duo 2 1 else
        if i = 3 then triple 3 2 1 else duo 4 3 := by
  rw [Machine.column,units,compact,compact,compact,compact]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl|rfl|rfl|rfl|e
  all_goals
    simp (disch := omega) only [depth_cell u,edge,if_pos,if_neg,Nat.reduceAdd,Nat.reduceSub]
    rfl

theorem print_digits (u : 3 ≤ h) (n : ℕ) : output units (grid h 4 n) = digits n := by
  unfold output digits
  apply congrArg Expr.ofColumns
  apply List.ext_getElem
  · simp
  intro i a b
  rw [List.length_ofFn,size] at a
  rw [List.getElem_ofFn,print_at u a]
  rcases i with _|_|_|_|i
  all_goals simp [List.getElem_cons_succ]

theorem presented_digits (n : ℕ) : Presents axis (grid H 4 n) (digits n) := by
  have o := ordinary enough (by decide : 2 ≤ 4) le_rfl n
  rw [← print_digits enough]
  exact presented ((output_ok valid o.marked (blank 4 n)).reads o) (blank 4 n)

theorem print_parents (u : 3 ≤ h) (n : ℕ) : output units (grid h 2 n) = parents n := by
  unfold output parents
  apply congrArg Expr.ofColumns
  apply List.ext_getElem
  · simp
  intro i a b
  rw [List.length_ofFn,size] at a
  rw [List.getElem_ofFn,Machine.column]
  simp only [compact]
  rcases i with _|_|j
  all_goals
    simp (disch := omega) only [depth_cell u,edge,if_pos,if_neg,Nat.reduceAdd,Nat.reduceSub,
      List.getElem_cons_succ,List.getElem_cons_zero,List.getElem_replicate]
    rfl

end R5ZEvenLow
