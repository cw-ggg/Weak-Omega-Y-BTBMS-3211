import R5ZRaisedYNative
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5ZRaisedY
open OmegaY.Normalization Scale Table Machine
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.StrongRun R5Z.LetterRun R5ZZoneYRun
variable {u v d e : Word} {s t : Expr} {a : Grid}

def upRow : Line → Line
  | x :: y :: r => x :: y :: y :: r.map (Option.map (Addr.map (push 2 1)))
  | _ => []

def downRow : Line → Option Line
  | x :: y :: z :: r => if z = y then some (x :: y :: r.map (Option.map (Addr.map (pull 2 1)))) else none
  | _ => none

def grid (w : Word) := rows (CrownThin.input w)

def raiseY (d : Word) : Word :=
  let a := grid (fullHead d)
  (LetterRun.decode (a.take 3 ++ (a.drop 2).map upRow)).drop 3

def lowerY (u : Word) : Option Word :=
  let a := grid (base u)
  ((a.drop 3).mapM downRow).map fun rs => (LetterRun.decode (a.take 2 ++ rs)).drop 2

theorem down_up (r : Line) (h : 2 ≤ r.length) : downRow (upRow r) = some r := by
  obtain _|⟨x,_|⟨y,r⟩⟩ := r
  · contradiction
  · contradiction
  have e : pull 2 1 ∘ push 2 1 = id := by
    funext j;simp only [Function.comp_apply,push,pull,id_eq];split <;> first | rfl | (split <;> omega)
  rw [upRow,downRow,if_pos rfl,List.map_map,List.map_congr_left (g:=id) (by
    intro i _;cases i <;> simp [Addr.map_map,e,Addr.map_id]),List.map_id]

theorem decode_grid (s : Expr) : LetterRun.decode (grid s.val) = s.val :=
  decode_rows (quickInput_ok s)

theorem length_grid (s : Expr) : (grid s.val).length = len s := by
  change (rows (quickInput s)).length = _
  rw [rows,List.length_map,List.length_range,(quickInput_ok s).len,code_n]

theorem undo_grid (d : Word) : ((grid d).drop 2 |>.map upRow).mapM downRow = some ((grid d).drop 2) := by
  rw [List.mapM_map]
  apply Cantor.Table.map_iff.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨rfl,fun i l _ => ?_⟩
  apply down_up
  simp [grid,rows,row,List.getElem_drop] at *

theorem pull_eq (i : ℕ) : pull 2 1 i = if i < 3 then i else i - 1 := by
  unfold pull;split <;> split <;> omega

/-- 源、目标的实表。除公共首段外只给逐行重复和重号。 -/
def Copies (u d : Word) :=
  (∃ t : Expr, t.val = base u) ∧
  (grid (base u)).take 3 = (grid (fullHead d)).take 3 ∧
  (grid (base u)).drop 3 = ((grid (fullHead d)).drop 2).map upRow

theorem grid_spec (h : Copies u d) (i : R5ZYZone.Internal d) :
    lowerY u = some d ∧ raiseY d = u ∧ u.length = d.length := by
  obtain ⟨⟨t,e⟩,k,l⟩ := h
  obtain ⟨_,s,b,_⟩ := i
  change s.val = fullHead d at b
  have z := decode_grid s;rw [b] at z
  have y := decode_grid t;rw [e] at y
  have g := length_grid s;rw [len,b] at g
  have f := length_grid t;rw [len,e] at f
  have q := congrArg (List.take 2) k
  rw [List.take_take,List.take_take] at q
  change (grid (base u)).take 2 = (grid (fullHead d)).take 2 at q
  refine ⟨?_,?_,?_⟩
  · simp only [lowerY,l,undo_grid,q,List.take_append_drop,z,Option.map_some];rfl
  · simp only [raiseY,←k,←l,List.take_append_drop,y];rfl
  have r := congrArg List.length l
  simp only [List.length_drop,List.length_map,f,g] at r
  simp only [base,anchor,fullHead,List.length_append,List.length_cons,
    List.length_nil] at r
  omega
end R5ZRaisedY
