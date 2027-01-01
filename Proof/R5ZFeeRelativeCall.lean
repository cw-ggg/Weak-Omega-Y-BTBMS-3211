import R5ZFeeRelativeInner
import R5ZFeeRelativeResult
import R5ZRaisedY
/-! 真实单字母入口和内头的末降分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

open R5ZZoneYRun R5ZRaisedY

theorem singleton : Letter.Admissible [head true] := by
  have a : RealHead [4,11,19,31,62,93,102] := real true
  have b := bare a (by unfold Above;decide) rfl
  exact b.2.1.resolve_left (by intro e;contradiction)

theorem inner_case : RealHead [4,10,35,60,63] ∧ ¬ Outer.Y.Candidate [10,35,60,63] ∧
    promote [4,10,35,60,63] = some (R5ZRaisedY.book [4,10,35,60,63],[[4,10,35,60,62]]) ∧
    demote (R5ZRaisedY.book [4,10,35,60,63]) [[4,10,35,60,62]] = some [4,10,35,60,63] := by
  obtain ⟨t,e,_,k,_⟩ := inner_grid
  have r : RealHead [4,10,35,60,63] := ⟨⟨⟨[10,35,60,63],rfl,by decide⟩,t,e,k⟩,
    [10,35,60,63],rfl,by unfold Above;decide⟩
  have b := bare r (by unfold Above;decide) rfl
  refine ⟨r,?_,b.1,b.2.2.1⟩
  simp only [Outer.Y.Candidate,Outer.Y.good];decide +kernel


def shortGrid (p : Bool) : Grid := fun i =>
  let q := if p then 1 else 0
  let l := if p then [(ground,0)] else []
  if i = q+1 then (single q 3,q) :: free q ++ (if p then [(ground,1)] else []) ++ l
  else if i = q+2 then [(single q 0,q+1),(single q 0,q)] ++ (if p then [(ground,2),(ground,1)] else []) ++ l
  else if i = 1 then l else []

def shortW (p : Bool) (z : Cell) := if z.2 = (if p then 2 else 1) then
    (if p ∧ z.1 = ground then 5 else 4) else 1

def shortY (p : Bool) := if p then [1,2,7,13] else [1,5,6]

theorem small_grid (p : Bool) : ∃ t : Expr, t.val = shortY p ∧ (code t).bit = bit (shortGrid p) := by
  let n := (shortY p).length
  have v : ∀ j, test (shortGrid p) n j := by
    intro j
    by_cases h : j < n
    · have a : (List.range n).all (test (shortGrid p) n) := by unfold n;cases p <;> decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : shortGrid p j = [] := by
      unfold n at h
      cases p <;> simp [shortY] at h <;> simp [shortGrid] <;> split_ifs <;> first | rfl | omega
    simp [test,domTest,r]
  have a : ∀ j ∈ List.range n, weightCheck (shortGrid p) (shortW p) j = true ∧ (shortGrid p j).Nodup := by
    unfold n;cases p <;> decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b⟩
  rw [digits b ((code_n _).symm.trans l) (W:=shortW p) (by simpa using a) (by cases p <;> rfl)]
  unfold n;cases p <;> decide +kernel
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
