import R5ZFullTowerPacketTable
import R5ZFullReadY
import R5ZStableLineBTExec
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

abbrev path (i : ℕ) := List.range (i+1)
abbrev single : BPacket := .mk [] one
abbrev slot (i : ℕ) := endSlot i true
abbrev fees (n i : ℕ) := batchFee (Tree.empty : Forest) one n i
abbrev branch (n l i : ℕ) := tower (Tree.empty : Forest) one n l i

theorem index (i : ℕ) : (path i).idxOf i = i := by
  rw [path,List.range_succ,List.idxOf_append_of_notMem (by simp),List.idxOf_cons_self,List.length_range,Nat.add_zero]

theorem take_path (i : ℕ) : (path i).take (i+1) = path i :=
  List.take_of_length_le (by simp [path])

theorem next_path (i : ℕ) : path i ++ [i+1] = path (i+1) := List.range_succ.symm

theorem member (i : ℕ) : i ∈ path i := List.mem_range.mpr (Nat.lt_succ_self _)

theorem lookup (i : ℕ) : (path i)[i]? = some i := List.getElem?_range (Nat.lt_succ_self _)

/-- 从实际附件首列数双裸，余段只接受空或一枚同父单裸。 -/
def unpack (z : ℕ) (active : List ℕ) (s : ℕ × Forest) : Option (ℕ × BPacket) := do
  guard (s.1 ∈ active)
  let d := (s.2.cols.takeWhile fun c => decide (c = bar z 2)).length
  let rest := s.2.cols.drop d
  let v ← if rest = [] then some Tree.empty else if rest = [bar z 1] then some one else none
  return (active.idxOf s.1,.mk (List.replicate d (plain Tree.empty)) v)

def pack (z : ℕ) (active : List ℕ) (f : ℕ × BPacket) : Option (ℕ × Forest) := do
  let p ← active[f.1]?
  let .mk xs v := f.2
  let d := count xs
  guard (xs.all plainBit ∧ (xs.drop d).isEmpty)
  let tail ← if v = Tree.empty then some [] else if v = one then some [bar z 1] else none
  return (p,forest (List.replicate d (bar z 2) ++ tail))

theorem unpack_pair (i : ℕ) : unpack (i+1) (path i) (pair i) = some (i,delta) := by
  simp only [unpack,pair,guard,member,if_true,Option.bind_eq_bind,Option.bind_some,index]
  simp only [Tree.cols,List.takeWhile_cons,if_pos (decide_eq_true (show
    [(i+1,(Tree.empty : Forest)),(i+1,Tree.empty)] = bar (i+1) 2 from rfl))];rfl

theorem unpack_last (i : ℕ) : unpack (i+1) (path i) (slot i) = some (i,single) := by
  simp only [unpack,slot,endSlot,guard,member,if_true,Option.bind_eq_bind,Option.bind_some,index]
  simp only [Tree.cols,List.takeWhile_cons,if_neg (show decide
    ([(i+1,(Tree.empty : Forest))] = bar (i+1) 2) ≠ true by simp [bar,List.replicate_succ])]
  simp only [List.length_nil,List.drop_zero,List.cons_ne_nil,if_false,if_pos (show
    [[(i+1,(Tree.empty : Forest))]] = [bar (i+1) 1] from rfl)];rfl

theorem pack_pair (i : ℕ) : pack (i+1) (path i) (i,delta) = some (pair i) := by
  simp only [pack,lookup,Option.bind_eq_bind,Option.bind_some];rfl

theorem pack_last (i : ℕ) : pack (i+1) (path i) (i,single) = some (slot i) := by
  simp only [pack,lookup,Option.bind_eq_bind,Option.bind_some];rfl

variable {A B : Type} {f : A → Option B} {a : A} {b : B}

theorem map_run (h : f a = some b) (n : ℕ) :
    (List.replicate n a).mapM f = some (List.replicate n b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.replicate_succ,List.mapM_cons,h,Option.bind_eq_bind,Option.bind_some,ih];rfl

theorem map_end (h : f a = some b) {a' : A} {b' : B} (t : f a' = some b') (n : ℕ) :
    (List.replicate n a ++ [a']).mapM f = some (List.replicate n b ++ [b']) := by
  rw [List.mapM_append,map_run h,List.mapM_cons,t];rfl

theorem fees_more {i n : ℕ} (lt : i+1 < n) : fees n i = List.replicate (i+1) (i,delta) := by
  rw [fees,batchFee,List.replicate_succ'];simp only [if_pos lt];rfl

theorem fees_end (i : ℕ) : fees (i+1) i = List.replicate i (i,delta) ++ [(i,single)] := by
  simp only [fees,batchFee,lt_self_iff_false,if_false];rfl

theorem row_end {i : ℕ} (h : 0 < i) : row i (i-1) true = List.replicate i (pair i) ++ [slot i] := by
  rw [row,Nat.sub_add_cancel h]

end R5ZFullTowerPacket
