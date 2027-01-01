import R5ZFeeRelativeCheck
import R5ZYZoneDomain
import R5ZZoneYRunHead
/-! 两份整数证书。true 表示第 4 列挂在第 3 列下，false 表示另起双裸。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def single (i d : ℕ) := Addr.sky.tip i d

def base := [(ground,1),(secondRow,1),(ground,0)]
def low (i : ℕ) := [(ground,i),(secondRow,i)]
def free (i : ℕ) := [(single i 0,i),(single i 1,i),(single i 2,i)]
def top (i : ℕ) := [(single i 1,i+1),((single i 1).tip (i+1) 0,i+1),
  ((single i 2).tip (i+1) 0,i+1),((single i 2).tip (i+1) 1,i+1),
  (single i 2,i+1),(single i 0,i+1),(single (i+1) 0,i+1),(single (i+1) 1,i+1)] ++ low (i+1)

def cols (p : Bool) : List (List Cell) :=
  let start := low 2 ++ base
  let k := (if p then low 3 else []) ++ start
  let m := free 4 ++ low 4 ++ k
  let f := top 4 ++ m
  [[],[(ground,0)],base, (single 2 3,2) :: free 2 ++ start, k,m,f,(ground,6)::f,
    [(ground,7),(ground,6),(ground,5)] ++ low 4 ++ k]

def table (p : Bool) : Grid := fun i => (cols p)[i]?.getD []

def wt (p : Bool) (z : Cell) : ℕ :=
  if z.1 = ground then [1,1,2,7,if p then 8 else 3,if p then 12 else 7,
    if p then 31 else 26,if p then 31 else 26][z.2]?.getD 1
  else if z.1 = secondRow then [1,1,1,5,1,4][z.2]?.getD 1
  else if z.2 = 5 then
    if z.1 < single 4 1 then 3 else if z.1 < single 4 2 then 2 else 1
  else 1

def full (p : Bool) := if p then [1,2,4,11,19,31,62,93,102] else [1,2,4,11,7,14,40,66,70]

theorem validation (p : Bool) : ∀ j, test (table p) 9 j := by
  intro j
  by_cases l : j < 9
  · have a : (List.range 9).all (test (table p) 9) := by cases p <;> decide +kernel
    exact List.all_eq_true.mp a _ (List.mem_range.mpr l)
  have r : table p j = [] := by
    rw [table,List.getElem?_eq_none (by change 9 ≤ j;omega)];rfl
  simp [test,domTest,r]

theorem weights (p : Bool) : ∀ j < 9, weightCheck (table p) (wt p) j = true ∧ (table p j).Nodup := by
  have a : ∀ j ∈ List.range 9, weightCheck (table p) (wt p) j = true ∧ (table p j).Nodup := by
    cases p <;> decide +kernel
  simpa using a

theorem ordered (p : Bool) : ∀ j < 9, (symbol (table p) j).Pairwise (· > ·) := by
  have a : ∀ j ∈ List.range 9, (symbol (table p) j).Pairwise (· > ·) := by cases p <;> decide +kernel
  simpa using a

theorem permitted (p : Bool) : check (table p) 9 2 := by cases p <;> decide +kernel

theorem actual_grid (p : Bool) : ∃ s : Expr, s.val = full p ∧ (code s).bit = bit (table p) ∧
    Local (code s) 2 ∧ ∀ j < 9, records (code s) j = symbol (table p) j := by
  obtain ⟨A,b,l,o⟩ := verified (validation p)
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,inside b l o (ordered p) (permitted p),fun j t => record b j (ordered p j t)⟩
  rw [digits b ((code_n _).symm.trans l) (weights p) rfl]
  cases p <;> decide +kernel
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
