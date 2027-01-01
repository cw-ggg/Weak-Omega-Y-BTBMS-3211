import R5ZCrownThinGraph
import R5ZLetterRunRead

/-! 最高标表的底父、最低格和 B 判别。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open Letter LetterRun StrongRun
variable {w : Expr} {j i p : ℕ} {R : Sheet}

def input (w : Word) : Sheet := (feed w).raw.cache

def cell (R : Sheet) (j i : ℕ) := strength (R.cols j) i

def parent (R : Sheet) (j : ℕ) :=
  Nat.findGreatest (fun p => (cell R j p).isSome = true) (j-1)

def low (R : Sheet) (j : ℕ) := decide (cell R j (parent R j) = some G)

def above (R : Sheet) (j : ℕ) := (row R j).any fun a =>
  match a with
  | none => false
  | some h => decide (second < h)

theorem cell_slot (l : j < len w) (i : ℕ) : Slot (code w) i j (cell (input w.val) j i) :=
  strength_slot ((quickInput_ok w).shows (l.trans_eq (code_n _).symm)) _

theorem touch_iff (l : j < len w) (i : ℕ) :
    (cell (input w.val) j i).isSome = true ↔ (code w).Touch i j := by
  have s := cell_slot l i
  cases e : cell (input w.val) j i with
  | none => rw [e] at s;exact iff_of_false (by decide) (fun ⟨k,t⟩ => s k t)
  | some k => rw [e] at s;exact iff_of_true rfl (touch s.1)

theorem parent_eq (l : j < len w) (b : (code w).Child p j) : parent (input w.val) j = p := by
  have a : p ≤ j-1 := Nat.le_sub_one_of_lt b.path.lt
  have c := (touch_iff l p).mpr b.path
  refine le_antisymm (le_of_not_gt (fun f => b.last f ?_)) (Nat.le_findGreatest a c)
  exact (touch_iff l _).mp (Nat.findGreatest_spec (P:=fun p => (cell (input w.val) j p).isSome = true) a c)

theorem parent_spec (b : R5Z.Thin.Block w) (h : 1 < j) (l : j < len w) :
    0 < parent (input w.val) j ∧ (code w).Child (parent (input w.val) j) j := by
  obtain ⟨p,⟨k,y⟩,_⟩ := last_parent b h l
  rw [parent_eq l y];exact ⟨k,y⟩

theorem low_iff (b : R5Z.Thin.Block w) (h : 1 < j) (l : j < len w) :
    low (input w.val) j = true ↔ ∃ p, LowParent w j p := by
  rw [low,decide_eq_true_eq]
  constructor
  · intro e
    exact ⟨_,(parent_spec b h l).2,e ▸ cell_slot l (parent (input w.val) j)⟩
  rintro ⟨p,k,z⟩
  rw [parent_eq l k];exact slot_unique (cell_slot l p) z

theorem above_iff (l : j < len w) : above (input w.val) j = true ↔ AboveB w j := by
  rw [above,row,List.any_eq_true]
  constructor
  · rintro ⟨a,m,h⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    have s := cell_slot l i
    change (match cell (input w.val) j i with | none => false | some k => decide (second < k)) = true at h
    cases e : cell (input w.val) j i <;> rw [e] at s h
    · contradiction
    exact ⟨_,_,s.1,of_decide_eq_true h⟩
  rintro ⟨g,i,y,k⟩
  refine ⟨_,List.mem_map_of_mem (List.mem_range.mpr (Table.lt y)),?_⟩
  have s := cell_slot l i
  change (match cell (input w.val) j i with | none => false | some h => decide (second < h)) = true
  cases e : cell (input w.val) j i <;> rw [e] at s
  · exact (s g y).elim
  exact decide_eq_true (k.trans_le (s.2 _ y))

end R5Z.CrownThin
