import R5ZFeeBoundaryMain
import R5ZFeeRelativeLive
/-! 否定旧接口的同一个词、同一组试写。整表与两份试写均按实际公用价读取。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section

theorem example_word : ∃ s : Expr, s.val = [1,2,4,11,19,31,62,93,102,8,20] ∧
    FirstFrom (code s) 2 2 7 3 ∧ ¬ Local (code s) 2 ∧ ¬ First (code s) 2 7 3 ∧
    ¬ Active.Result s 2 7 3 publicRow ∧ ¬ Actual (code s) original ∧
    TreeOrder (code s) ∧ Readable (code s) original ∧ Trials s 2 7 3 publicRow ∧
    ∀ u v n, ActualTrial s u v 2 7 3 publicRow n →
      ¬ Early (code u) (code v) 2 7 ∧ Result (code u) (code v) 2 7 ∧
      body (code s) 2 < body (code u) 2 ∧ body (code v) 9 < body (code s) 9 := by
  obtain ⟨s,e,w,t,h,a,p,k,b,_,z,j⟩ := Cert.counterexample
  have l : (code s).n ≤ 3+7+1 := by rw [code_n,len,e];decide
  have y := free (A:=code s) (d:=7) (by decide : 2+2 < 3+7+3)
  have o := (split (code_order _) w t.bit p).mpr ⟨y,terminal (code_order _) l⟩
  obtain ⟨trial,raw⟩ := assembled a w t h p o
  exact ⟨s,e,w,fun c => c w.start w.over,k,j,b.2,o,raw,trial,
    fun u v n f => ⟨(z u v n f).2.2.2,each w t h p y f,f.older,f.short (by decide)⟩⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
