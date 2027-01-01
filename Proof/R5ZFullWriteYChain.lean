import R5ZFullWriteYFill
import R5ZFullReadYEdge
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFullWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY R5Z.StrongRun R5Z.LetterRun
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5ZFullReadY (Chain)
variable {s : Expr} {A : Table} {R : Sheet} {i j n : ℕ}

theorem copy_cell (r : Records A R) (e : A.Edge j (j+1) (bare j 1)) (t : i < j) :
    strength (R.cols (j+1)) i = strength (R.cols j) i := by
  have a := r.shows (Table.bound e.bit)
  have b := r.shows (Nat.lt_of_succ_lt (Table.bound e.bit))
  apply strength_of_slot a
  have m : ∀ g, A g i (j+1) ↔ A g i j := by
    intro g
    by_cases h : g ≤ bare j 1
    · exact Table.branch e.bit t h
    have l {k} (v : A g i k) : False := h
      (Addr.lt_tip (valid v) ((size v).trans t) (Addr.lt_sky (pos v)) _).le
    exact ⟨fun v => (l v).elim,fun v => (l v).elim⟩
  have q := strength_slot b i
  cases u : strength (R.cols j) i <;> rw [u] at q <;> simpa only [Letter.Slot,m] using q

theorem copy_row (r : Records A R) (e : A.Edge j (j+1) (bare j 1)) :
    row R (j+1) = row R j ++ [some (bare j 1)] := by
  rw [row,row,List.range_succ,List.map_append,List.map_singleton,
    strength_eq (r.shows (Table.bound e.bit)) e]
  exact congrArg (· ++ [some (bare j 1)]) (List.map_congr_left fun _ h =>
    copy_cell r e (List.mem_range.mp h))

def own (i : ℕ) : Symbol := [Outer.entry (i+2) (bare (i+2) 1)]

def front (R : Sheet) (k : ℕ) := (List.range k).map (row R)

theorem start (r : Records (code s) R) (a : s.val.take 3 = [1,2,4]) : anchors = front R 3 := by
  have p := Fee.relative a
  have e : (code s).Edge 0 1 ground := ⟨p.first.bit,p.first.high⟩
  have f : (code s).Edge 1 2 secondRow := ⟨p.second.bit,p.second.high⟩
  have g : (code s).Edge 0 2 ground :=
    ⟨Table.trans e.bit f.bit first_lt.le,fun ⦃h⦄ v => e.high ((Table.branch f.bit Nat.one_pos
      (Addr.lt_tip (valid v) ((size v).trans Nat.one_pos) (Addr.lt_sky (pos v)) _).le).mp v)⟩
  change anchors = [[],[strength (R.cols 1) 0],[strength (R.cols 2) 0,strength (R.cols 2) 1]]
  rw [strength_eq (r.shows (Table.bound e.bit)) e,strength_eq (r.shows (Table.bound g.bit)) g,
    strength_eq (r.shows (Table.bound f.bit)) f];rfl

theorem built (r : Records (code s) R) (a : s.val.take 3 = [1,2,4]) (c : Chain (code s) n)
    (t : i ≤ n) : fill ((List.range i).map own) = some (front R (i+3)) := by
  induction i with
  | zero => exact congrArg some (start r a)
  | succ i ih =>
    have h := ih (by omega)
    unfold fill at h ⊢
    rw [List.range_succ,List.map_append,List.foldlM_append,h,Option.bind_eq_bind,Option.bind_some]
    have f : fillRow (front R (i+3)) (own i) = some (row R (i+3)) := by
      rw [copy_row r (c i t)]
      simp [fillRow,own,Outer.entry,front,Addr.deg,bare]
    rw [List.map_singleton,List.foldlM_cons,f]
    have j : front R (i+1+3) = front R (i+3) ++ [row R (i+3)] := by
      rw [front,front,List.range_succ,List.map_append,List.map_singleton]
    rw [j];rfl

open R5ZYLiftPosition (b)

theorem decoded {w : Y} (hn : 1 ≤ n) (p : LetterRun.entry (b n) = [w]) :
    (fill ((List.range n).map own)).map (fun g => (LetterRun.decode g).drop 2) = some w := by
  obtain ⟨t,e,a,l,c⟩ := R5ZFullReadY.chain hn p
  have r := quickInput_ok t
  have h : front (quickInput t) (n+3) = rows (quickInput t) := by
    rw [front,rows,r.len,code_n,l]
  rw [built r a c le_rfl,h,Option.map_some,decode_rows r,e];rfl
end R5ZFullWriteY
