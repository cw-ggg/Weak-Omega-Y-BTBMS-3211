import R5ZEvenFamilyGroups
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5Z.Failure.FeeStar
open R5ZStableScanY R5ZStableEntryY R5Z.LetterRun
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
open R5ZFullWriteY (anchors)
open R5ZEvenY (recordsAt)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)
variable {s : Expr} {n i : ℕ}

def rootLine : Line := [some ground,some secondRow,some publicRow]
def highLine (k : ℕ) : Line := [some ground,some secondRow,some secondRow,some secondRow] ++
  List.replicate k none

def table (n : ℕ) : Grid := anchors ++ [rootLine] ++ (List.range n).map highLine

theorem line (k : ℕ) : (List.range (k+4)).map (strength (colAt 4)) = highLine k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : strength (colAt 4) (k+4) = none := by
      rw [strength,List.filter_eq_nil_iff.mpr]
      · rfl
      intro p m
      have h : ∀ p ∈ colAt 4, p.2 ≤ 3 := by decide +kernel
      have := h p m
      simp only [decide_eq_true_eq];omega
    rw [show k+1+4 = (k+4).succ by omega,List.range_succ,List.map_append,ih,List.map_singleton,
      a,highLine,highLine,List.replicate_succ',List.append_assoc]

theorem sheet_rows (n : ℕ) : StrongRun.rows (sheet n) = table n := by
  change (List.range (n+4)).map (fun i => (List.range i).map (strength (grid n i))) = _
  rw [show n+4 = 4+n by omega,List.range_add,List.map_append,table]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro i m
  have h := List.mem_range.mp m
  dsimp only [Function.comp_apply]
  rw [at_high (by omega) (by omega),Nat.add_comm];exact line _

theorem physical (n : ℕ) : StrongRun.rows (CrownThin.input (original n)) = table n ∧
    LetterRun.decode (table n) = original n := by
  obtain ⟨s,e,_,r⟩ := native n
  rw [←e,←sheet_rows]
  exact ⟨R5ZYLiftPosition.row_unique (quickInput_ok s) r,decode_rows r⟩

theorem map_high {α : Type} {f : ℕ → α} {x : α} (h : ∀ i, 4 ≤ i → i < n+4 → f i = x) :
    (List.range' 4 n).map f = List.replicate n x := by
  have k : (List.range' 4 n).map f = (List.range' 4 n).map (fun _ => x) := by
    apply List.map_congr_left
    intro i m
    have := List.mem_range'_1.mp m
    exact h i (by omega) (by omega)
  rw [k,List.map_const',List.length_range']

theorem strict_rows (e : s.val = original n) (b : (code s).bit = bit (grid n)) :
    after (code s) 2 = recordsAt 3 n := by
  rw [after,code_n,len,e,length,show n+4-(2+1) = n+1 by omega,List.range'_succ,List.map_cons,
    recorded b (by omega) (by omega),recordsAt]
  apply congrArg (List.cons _)
  apply map_high
  intro i l u
  rw [recorded b (by omega) u,tag,if_neg (by omega),if_neg (by omega)]

theorem book (n : ℕ) : R5ZFullReadY.book (original n) = [(ground,2),(secondRow,2),(publicRow,2)] ::
    List.replicate n [(ground,3),(secondRow,3)] := by
  obtain ⟨s,e,_,r⟩ := native n
  have t (i : ℕ) (h : i < n+4) : R5ZFullReadY.eventsAt (original n) i = R5ZFullReadY.emit (grid n i) := by
    rw [←e,R5ZFullReadY.actual_rows,←R5ZFullReadY.emit_eq (r.shows (j:=i) (by rw [code_n,len,e,length];exact h))];rfl
  rw [R5ZFullReadY.book,length,show n+4-3 = n+1 by omega,List.range'_succ,List.map_cons,t 3 (by omega),
    low_col n (by decide)]
  apply congrArg (List.cons _)
  apply map_high
  intro i l u
  rw [t i u,at_high l u];rfl
end R5ZEvenFamily
