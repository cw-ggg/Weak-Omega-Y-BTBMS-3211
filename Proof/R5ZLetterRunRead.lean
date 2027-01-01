import R5ZLetterEntry
import R5ZStrongRun

/-! 从最高标三角表还原整列。空格无真位，非空格枚举该处所有不高于最高标的可用地址。 -/
set_option autoImplicit false
namespace R5Z.LetterRun
open OmegaY.Normalization Scale Table Machine
open OmegaY.Expansion Dynamics
open R5Z.Letter R5Z.StrongRun

abbrev Line := List (Option Addr)
abbrev Grid := List Line

variable {A : Table} {R : Sheet} {M : Mat} {C : Col} {j i : ℕ} {a : Option Addr}

theorem strength_of_slot (r : Reads A j C) (h : Slot A i j a) : strength C i = a := by
  cases a with
  | none => exact empty_cell r (fun ⟨k,b⟩ => h k b)
  | some k => exact strength_eq r ⟨h.1,fun ⦃g⦄ => h.2 g⟩

theorem strength_slot (r : Reads A j C) (i : ℕ) : Slot A i j (strength C i) := by
  obtain ⟨a,h⟩ := slot_exists A i j
  rw [strength_of_slot r h];exact h

def expandLine (M : Mat) (j : ℕ) (c : Line) : Col :=
  (List.range j).flatMap fun i =>
    match c[i]?.getD none with
    | none => []
    | some k => through (M i) i k

def expandRows (a : Grid) (n : ℕ) : Mat :=
  (List.range n).foldl (fun M j => setAt M j (expandLine M j (a[j]?.getD []))) (fun _ => [])

def restore (a : Grid) : Sheet := ⟨a.length,expandRows a a.length⟩

def decode (a : Grid) : Word := readQuick (restore a).cache

theorem expandLine_reads (r : Reads A j (R.cols j)) (v : Shows A M j) :
    Reads A j (expandLine M j (row R j)) := by
  have at_i {i} (l : i < j) : (row R j)[i]?.getD none = strength (R.cols j) i := by
    rw [row,List.getElem?_map,List.getElem?_range l];rfl
  intro k t
  constructor
  · intro y
    obtain ⟨i,b,z⟩ := List.mem_flatMap.mp y
    have l := List.mem_range.mp b
    rw [at_i l] at z
    cases e : strength (R.cols j) i with
    | none => simp [e] at z
    | some h =>
      rw [e] at z
      have bit := strength_bit r e
      obtain ⟨rfl,p,q⟩ := (through_iff (v l) (loc bit)).mp z
      exact Table.lower bit p q
  intro y
  have l := Table.lt y
  obtain ⟨h,b⟩ := (touch y).edge
  apply List.mem_flatMap.mpr
  refine ⟨t,List.mem_range.mpr l,?_⟩
  rw [at_i l,strength_eq r b]
  exact (through_iff (v l) (loc b.bit)).mpr ⟨rfl,loc y,b.high y⟩

theorem restore_records (r : Records A R) : Records A (restore (rows R)) := by
  have len : (rows R).length = A.n := by rw [rows,List.length_map,List.length_range,r.len]
  refine ⟨len,?_⟩
  change Shows A (expandRows (rows R) (rows R).length) A.n
  rw [len]
  suffices ∀ n, n ≤ A.n → Shows A (expandRows (rows R) n) n from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ ⦃_⦄ h => (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    intro l
    have e : (rows R)[j]?.getD [] = row R j := by
      rw [rows,List.getElem?_map,List.getElem?_range (show j < R.n by rw [r.len];exact l)]
      rfl
    rw [expandRows,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,e]
    have v := ih (Nat.le_of_succ_le l)
    exact v.add (expandLine_reads (r.shows l) v)

theorem decode_rows {s : Expr} (r : Records (code s) R) : decode (rows R) = s.val := by
  rw [decode,readQuick_eq,(restore_records r).cache.read]

end R5Z.LetterRun
