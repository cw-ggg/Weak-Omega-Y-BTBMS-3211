import R5ZFullWriteYFill
import R5ZFullReadYSwap
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY R5ZYLiftPosition
open R5ZStableLineY (leaf unit)
open OmegaY.Normalization.Scale Table

def pair (k : ℕ) (p : Bool) : List YTree :=
  let d := up (k+1,0)
  let t : YTree := .mk (.odd 1 [(1,d),(1,up (0,p.toNat))] []) empty
  [.mk (.odd 0 [(0,d)] [t]) empty]

def recordsPair (k : ℕ) (p : Bool) : List Symbol :=
  [[entry 2 (bare 2 (k+1))],[entry 3 (bare 3 p.toNat)]]

theorem emitted (p : Bool) : render (pair 0 p) = some (recordsPair 0 p) := by
  cases p <;> decide +kernel

theorem filled (p : Bool) : fill (recordsPair 0 p) = some (StrongRun.rows (grid 2 (p.toNat+1))) := by
  cases p <;> decide +kernel

theorem write_pair (p : Bool) : writeY (pair 0 p) = some (block p.toNat) := by
  rw [writeY,emitted,Option.bind_eq_bind,Option.bind_some,filled,Option.bind_eq_bind,
    Option.bind_some,decode_grid le_rfl (by cases p <;> decide)]
  cases p <;> rfl

theorem write_tree (p : Bool) : writeY [R5ZFullReadY.tree p] = some (block p.toNat) :=
  write_pair p

theorem round_pair (p : Bool) :
    (R5ZFullReadY.read (block p.toNat)).bind writeY = some (block p.toNat) := by
  rw [R5ZFullReadY.actual,Option.bind_some,write_tree]
end R5ZFullWriteY
