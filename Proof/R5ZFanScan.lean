import R5ZFanRecover
import R5ZFanIndex

/-! `letters.cpp` 先截块再作带阈值的递归换号，在单根原生项上与 `blocks` 相同。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x y : Cut} {i : ℕ}

def down (i : ℕ) (p : ℕ) := if i ≤ p then p + 1 - i else p

def scanAt (f : Forest) (i : ℕ) : Forest := Tree.map (down i) (trim (tailAt f i))

def scanBlocks (f : Forest) := (sites 1 f.cols.tail).map (scanAt f)

def scanLetters (f : Forest) : List Forest :=
  let ds := (scanBlocks f).filter isDouble
  if 1 < cut f then prepend (lift (high f)) ds else ds

theorem scan_site (h : ChildAt x.val.val i) : scanAt x.val.val i = block x.val.val i := by
  have t : down i ∘ shiftVal 1 (i-1) = id := by
    have p := h.pos
    funext n;simp only [Function.comp_apply,down,shiftVal,id_eq];split_ifs <;> omega
  rw [scanAt,← h.restore,trim_shift,shift,treeMap_map,t,treeMap_id];rfl

theorem scan_blocks (h : Clean x) : scanBlocks x.val.val = blocks x.val.val := by
  obtain ⟨_,e,n⟩ := clean_cols h
  apply List.map_congr_left
  intro i m
  exact scan_site ((sites_mem (E:=x.val.val) (i:=1) (by rw [List.drop_one]) (by rw [e];exact n)).mp m).2

theorem scan_letters (h : Clean x) : scanLetters x.val.val = letters x.val.val := by
  rw [scanLetters,scan_blocks h];rfl

theorem scan_rank (s : Strong x.val.val) (t : Strong y.val.val) :
    scanLetters x.val.val < scanLetters y.val.val ↔ R5TriProbe.R x < R5TriProbe.R y := by
  rw [scan_letters ((strong_raw _).mp s).1,scan_letters ((strong_raw _).mp t).1,letters_rank s t]
end R5ZFan
