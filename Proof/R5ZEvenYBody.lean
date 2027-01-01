import R5ZFullWriteYChain
import R5ZFullWriteYMass
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5Z.Outer R5Z.Fee R5ZStableScanY R5ZFullWriteY
open R5Z.LetterRun (Grid Line)
open R5Z.StrongRun (rows row)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)

/-- 原名 0,1 不动，骨架名 2 从物理列 i 开始。此处只处理无弱区的连续实列。 -/
def place (i j : ℕ) := if j < 2 then j else i + (j-2)
def unplace (i j : ℕ) := if j < 2 then j else j-i+2

def move (i : ℕ) (c : Line) : Line := (c.drop 2).map (Option.map (Addr.map (place i)))
def undo (i : ℕ) (c : Line) : Line :=
  some ground :: some secondRow :: c.map (Option.map (Addr.map (unplace i)))

theorem reverse_move {i : ℕ} (b : 2 ≤ i) {c : Line}
    (h : c.take 2 = [some ground,some secondRow]) : undo i (move i c) = c := by
  have e : unplace i ∘ place i = id := by
    funext j; simp only [Function.comp_apply,unplace,place,id_eq];split_ifs <;> omega
  have k : Option.map (Addr.map (unplace i)) ∘ Option.map (Addr.map (place i)) = id := by
    funext a;cases a <;> simp [Addr.map_map,e,Addr.map_id]
  rw [undo,move,List.map_map,k,List.map_id]
  exact (show [some ground,some secondRow] ++ c.drop 2 = c by rw [←h,List.take_append_drop])

def spine (w : Y) := (rows (CrownThin.input w)).drop 3

def readSpine (i : ℕ) (tail : Grid) := LetterRun.decode (anchors ++ tail.map (undo i))

/-- 在补表前抽回连续实列。只约束局部表的前三锚与首两格。 -/
theorem recover_spine {s : Expr} (first : s.val.take 3 = [1,2,4]) {i : ℕ} (b : 2 ≤ i)
    (a : ∀ c ∈ spine s.val, c.take 2 = [some ground,some secondRow]) :
    readSpine i ((spine s.val).map (move i)) = s.val := by
  have k : ((spine s.val).map (move i)).map (undo i) = spine s.val := by
    rw [List.map_map];exact (List.map_congr_left (g:=id) (fun _ m => reverse_move b (a _ m))).trans (List.map_id _)
  have r := quickInput_ok s
  have l : 3 ≤ (quickInput s).n := by
    have t := congrArg List.length first
    rw [List.length_take] at t
    rw [r.len,code_n];exact le_trans (le_of_eq t.symm) (min_le_right _ _)
  have w : (rows (quickInput s)).take 3 = anchors := by
    rw [start r first,rows,←List.map_take,List.take_range,min_eq_left l];rfl
  rw [readSpine,k,spine,←w]
  change LetterRun.decode ((rows (quickInput s)).take 3 ++ (rows (quickInput s)).drop 3) = _
  rw [List.take_append_drop,LetterRun.decode_rows r]

def payload (b : Y) : Option Y := do
  let xs := b.map Equiv.intEquivNat.symm
  guard (xs.all (fun x => decide (0 ≤ x)))
  let w := xs.map Int.toNat
  guard (w.take 3 == [1,2,4] && (w.drop 3).all (fun x => decide (4 < x)))
  return w

def reindexed (z i : ℕ) (c : Line) : Symbol :=
  ((move i c).zipIdx i).reverse.filterMap (fun a => a.1.map (entry a.2)) ++ R5ZStableLineY.evenRow z

def highStep (z : ℕ) (t : YTree) (next : ℕ → Option (List Symbol)) (i : ℕ) : Option (List Symbol) := do
  let .mk (.even k b []) (.mk [] []) := t | none
  guard (k.val == 2)
  let w ← payload b
  let rs := R5ZStableLineY.evenRow z :: (spine w).map (reindexed z i)
  return rs ++ (← next (i+rs.length))

def highRows (z i : ℕ) (hs : List YTree) := hs.foldr (highStep z) (fun _ => some []) i
end R5ZEvenY
