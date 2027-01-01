import R5ZCrownThinMachine

/-! 从第 2 列起，删 0 格并将每个正号减一。空列和空格直接保留。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open Letter LetterRun StrongRun
variable {w s : Expr} {j i n : ℕ}

def reverseRow (R : Sheet) (j : ℕ) := (row R (j+1)).tail.map unshift

def reverseGrid (R : Sheet) (n : ℕ) := (List.range (n-1)).map (reverseRow R)

def unpack (R : Sheet) (n : ℕ) := LetterRun.decode (reverseGrid R n)

theorem segment_width (a : Segment w n s) (h : 2 ≤ n) : len s = n-1 := by
  unfold Letter.Segment at a
  split at a
  · next e => rw [len,a,e];rfl
  have := a.left;omega

theorem prefix_cell (l : j < len w) (b : j < n) (i : ℕ) :
    Slot (code (Dynamics.take w n)) i j (cell (input w.val) j i) := by
  rw [code_take]
  have z := cell_slot l i
  cases e : cell (input w.val) j i <;> rw [e] at z
  · exact fun h m => z h (take_bit.mp m).2
  exact ⟨take_bit.mpr ⟨b,z.1⟩,fun h m => z.2 h (take_bit.mp m).2⟩

theorem reverseRow_eq (a : Segment w n s) (h : 2 ≤ n) (l : n ≤ len w) (b : j < n-1) :
    reverseRow (input w.val) j = row (quickInput s) j := by
  rw [reverseRow,row,List.range_succ_eq_map,List.map_cons,List.tail_cons,row,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i m
  have y := List.mem_range.mp m
  have c := prefix_cell (show j+1 < len w by omega) (show j+1 < n by omega) (i+1)
  have u := segment_width a h
  unfold Letter.Segment at a
  rw [if_neg (show n ≠ 2 by omega)] at a
  exact (strength_of_slot ((quickInput_ok s).shows (by rw [code_n];omega : j < (code s).n))
    (a.rows y (by omega) c)).symm

theorem reverseGrid_eq (a : Segment w n s) (h : 2 ≤ n) (l : n ≤ len w) :
    reverseGrid (input w.val) n = rows (quickInput s) := by
  rw [reverseGrid,rows,(quickInput_ok s).len,code_n,segment_width a h]
  exact List.map_congr_left fun _ m => reverseRow_eq a h l (List.mem_range.mp m)

theorem unpack_eq (a : Segment w n s) (h : 2 ≤ n) (l : n ≤ len w) :
    unpack (input w.val) n = s.val := by
  rw [unpack,reverseGrid_eq a h l,decode_rows (quickInput_ok s)]

end R5Z.CrownThin
