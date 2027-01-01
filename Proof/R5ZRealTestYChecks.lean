import R5ZRealTestY
import R5ZFeeRelativeGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRealTestY.Check
open R5ZZoneYRun

theorem malformed : ¬ RealHead [] ∧ ¬ RealHead [3,7] ∧ ¬ RealHead [4,0] ∧ ¬ RealHead [4,6] := by
  simp only [← iff_real]
  decide +kernel

theorem minimum : RealHead [4] ∧ RealHead [4,7] := by
  simp only [← iff_real]
  decide +kernel

open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces.Forest.Relative R5Z.Failure.FeeStar R5Z.Outer
open OmegaY.Normalization Scale Table
open OmegaY.Expansion.Dynamics (Expr)

/-- 两份证书仅末列不同。 -/
def grid (up : Bool) : Cert.Grid := fun j =>
  let k := Cert.low 2 ++ Cert.base
  [[],[(ground,0)],Cert.base,k,k,if up then [4,2,1,0].map (ground,·) else k][j]?.getD []

def weight (p : Cert.Cell) := if p = (ground,2) then 2 else if p = (ground,4) then 3 else 1

theorem checked (up : Bool) : ∃ s : Expr, s.val = [1,2,4,7,7,if up then 8 else 7] ∧
    (code s).bit = Cert.bit (grid up) ∧ (code s).n = 6 := by
  have v : ∀ j, Cert.test (grid up) 6 j := by
    intro j
    by_cases h : j < 6
    · have a : (List.range 6).all (Cert.test (grid up) 6) := by cases up <;> decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have b : grid up j = [] := by
      rw [grid,List.getElem?_eq_none (by change 6 ≤ j;omega)]
      rfl
    simp [Cert.test,Cert.domTest,b]
  have a : ∀ j ∈ List.range 6, Cert.weightCheck (grid up) weight j = true ∧ (grid up j).Nodup := by
    cases up <;> decide +kernel
  obtain ⟨A,b,l,o⟩ := Cert.verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,l⟩
  rw [Cert.digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  cases up <;> decide +kernel

theorem border : test [4,7,7,7] = true ∧ HeadShape [4,7,7,8] ∧ test [4,7,7,8] = false := by
  obtain ⟨s,a,b,l⟩ := checked false
  obtain ⟨t,e,c,n⟩ := checked true
  have k : ∀ j ∈ List.range 6, (Cert.symbol (grid false) j).Pairwise (· > ·) := by decide +kernel
  have ok := Cert.inside (r:=2) b l (code_order _) (by simpa using k) (by decide +kernel)
  have ret : (code t).Return 3 (3+1) := by intro h i _;rw [c];rfl
  have bad : (code t).Over 3 1 4 := by
    refine (over_iff (code_order _) ret (by decide)).mpr ⟨by decide,by omega,by intros;omega,?_⟩
    rw [Cert.record c 4 (by decide +kernel),Cert.record c (4+1) (by decide +kernel)]
    decide +kernel
  refine ⟨?_,(iff_shape _).mp (by decide +kernel),?_⟩
  · rw [test,Bool.and_eq_true]
    have v := (iff_local s).mpr ok
    rw [a] at v
    exact ⟨by decide +kernel,v⟩
  apply Bool.eq_false_iff.mpr
  intro q
  rw [test,Bool.and_eq_true] at q
  exact (iff_local t).mp (by rw [e];exact q.2) (by decide : 2 ≤ 3) bad

end R5ZRealTestY.Check
