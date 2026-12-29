import R5HighUpEntry

/-! 真实首切反例及其秩后果。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA.Second
open R5WEqualityWindow R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {K n : ℕ}

/-- 若所求严格号失败，则在事先指定的任一表程序上都有实际的首切，
其原始降列通过所有后代核验，底名已有候选，且不能满足末切传递规则。 -/
theorem uncontinued (P : R5HighAux.Old.Tables K (n+6))
    (fail : ¬ R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    ∃ x : Case P, letI := numOrder x.B.H
      ∃ (_ : Zero (Num x.B.V)) (e : Entry x.B.H K n x.z),
        e.opening.Bad ∧ ¬e.opening.Continues (n+1) K := by
  obtain ⟨B,r,t,⟨z,g⟩,T,s,q⟩ := namedExecution P fail
  let x : Case P := ⟨B,r,t,z,g,T,s,q⟩
  letI := numOrder x.B.H
  obtain ⟨o,⟨e⟩⟩ := entry x
  letI := o
  exact ⟨x,o,e,e.bad,fun w => e.opening.good r.fuse w e.bad⟩

theorem fromCuts (P : R5HighAux.Old.Tables K (n+6))
    (run : ∀ x : Case P, letI := numOrder x.B.H
      ∀ [Zero (Num x.B.V)] (e : Entry x.B.H K n x.z), e.opening.Continues (n+1) K) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) := by
  by_contra h
  obtain ⟨x,o,e,_,f⟩ := uncontinued P h
  letI := o
  exact f (run x e)

/-- 仅以各真实首切的后续执行为前提。正向界、闭根坏性、底名候选、
有限式旧迹、末切矛盾和编号换算均已有证明。 -/
theorem endpointFromCuts (K : ℕ)
    (run : ∀ n, ∃ P : R5HighAux.Old.Tables K (n+6),
      ∀ x : Case P, letI := numOrder x.B.H
        ∀ [Zero (Num x.B.V)] (e : Entry x.B.H K n x.z), e.opening.Continues (n+1) K) :
    R5TriProbe.follow (BTBMS.seed 3) (R5TriProbe.address (K+1)) = some (R5TriProbe.L (K+1)) ∧
    R5TriProbe.R (R5TriProbe.node (K+1)) = b (K+2) ∧
    termRank K < b (K+2) ∧ b (K+2) < termRank (K+1) ∧
    Nonempty (pred (R5TriProbe.node (K+1)).val ≃r Subrel Before (fun y => Before y (root (K+2)))) := by
  apply seed K
  intro n
  obtain ⟨P,h⟩ := run n
  exact fromCuts P h

end R5HighUp
