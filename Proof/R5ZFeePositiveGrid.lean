import R5ZFeePositiveCriterion
import R5ZFeeRelativeGrid
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
namespace Sample
open Cert
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
abbrev highRow := Cert.single 2 1

def cells (i : ℕ) := [(publicRow,i)] ++ Cert.low i

def highCells (i : ℕ) := [(Cert.single i 0,i),(highRow,i),(highRow.tip i 0,i)] ++ cells i

def grid (p : Bool) : Grid := fun j =>
  let a := (highRow,2) :: cells 2 ++ base
  let b := cells 3 ++ a
  let c := [[],[(ground,0)],base,a]
  let endCols := if p then [highCells 3 ++ a,b,(Cert.single 5 1,5) :: highCells 5 ++ b]
      else [b,highCells 4 ++ b]
  (c ++ endCols)[j]?.getD []

def word (p : Bool) := if p then [1,2,4,9,23,19,41] else [1,2,4,9,19,40]

def wt (z : Cert.Cell) : ℕ :=
  if z.1 = ground then [1,1,2,5,10,10][z.2]?.getD 1
  else if z.1 = secondRow then [1,1,1,3,5,5][z.2]?.getD 1
  else if z.2 ≥ 3 ∧ z.1 < highRow then 2 else 1

def width (p : Bool) : ℕ := if p then 2 else 1

theorem real (p : Bool) : ∃ s : Expr, s.val = word p ∧ (code s).bit = Cert.bit (grid p) ∧
    (code s).n = 5+width p ∧ ∀ j < 5+width p, records (code s) j = symbol (grid p) j := by
  have v : ∀ j, Cert.test (grid p) (5+width p) j := by
    intro j
    by_cases h : j < 5+width p
    · have a : (List.range (5+width p)).all (Cert.test (grid p) (5+width p)) := by cases p <;> decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : grid p j = [] := by
      cases p <;> rw [grid,List.getElem?_eq_none (by exact le_of_not_gt h)] <;> rfl
    simp [Cert.test,domTest,r]
  have a : ∀ j ∈ List.range (5+width p), weightCheck (grid p) wt j = true ∧ ((grid p) j).Nodup := by
    cases p <;> decide +kernel
  have k : ∀ j ∈ List.range (5+width p), (symbol (grid p) j).Pairwise (· > ·) := by cases p <;> decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,l,fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [Cert.digits b ((code_n _).symm.trans l) (W:=wt) (by simpa using a) (by cases p <;> rfl)]
  cases p <;> decide +kernel

variable {p : Bool}

def pre (p : Bool) : Grid := fun j => if j < 4+width p then grid p j else []

theorem allowed (b : A.bit = Cert.bit (grid p)) (o : A.Ordered) (l : A.n = 5+width p) :
    Local (A.take (4+width p)) 2 := by
  have h : (A.take (4+width p)).bit = Cert.bit (pre p) := by
    funext g i j
    by_cases t : j < 4+width p
    · exact propext (by rw [take_same A _ t,b];unfold Cert.bit pre;rw [if_pos t])
    apply propext
    refine iff_of_false (fun e => t ?_) (by simp [Cert.bit,pre,t])
    have m := Table.bound e
    rw [take_n] at m;omega
  have a : ∀ j ∈ List.range (4+width p), (symbol (pre p) j).Pairwise (· > ·) := by cases p <;> decide +kernel
  exact Cert.inside (n:=4+width p) h (by rw [take_n,l];omega) (o.take _) (by simpa using a)
    (by cases p <;> decide +kernel)
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
