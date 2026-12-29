import R5HighUpRank
import R5HighUpBackground

/-! 第一分支在所有签名上已足够。直接限制未补齐的边，再对新域补齐。 -/
set_option autoImplicit false
namespace R5HighUp
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree.Build.Relative
variable {K r p : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r p N R O} {D : SetTree.Arithmetic C.test C.sets} {S : Signature K r p}

theorem subset_truth (k n : ℕ) : numberTruth
    ((Descent.domain (restricted k n).dom 0).imp (Descent.domain (original k).dom 0)) := by
  have f (d : Option ℕ) : (Descent.domain d 0).firstOrder := by cases d <;> trivial
  have fo : ((Descent.domain (restricted k n).dom 0).imp
      (Descent.domain (original k).dom 0)).firstOrder := by
    simp only [Formula.imp,Formula.firstOrder,f,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [Formula.real_imp,Descent.domain_real,Descent.domain_real]
  exact subset k n _

omit [Nonempty N] in
theorem subset_internal (g : Good C S) (k n : ℕ) (x : N) :
    Descent.inside C.test (restricted k n).dom x → Descent.inside C.test (original k).dom x := by
  let v : Val N R O := ⟨fun _ => x,fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  have h := (C.numbers g.n _ v).mp (g.truth _ (subset_truth k n) v)
  rw [Formula.real_imp,Descent.domain_real,Descent.domain_real] at h
  exact h

theorem firstInduct (g : Good C S) {a : SetTree.Obj D} (h : First a) (k n : ℕ) :
    Induct C.sets (Declared.padded C.test (restricted k n).dom (restricted k n).rel) := by
  obtain ⟨U,V,M,⟨P⟩⟩ := firstModel g h (k+1)
  letI : Nonempty U := ⟨M.omega⟩
  have old : Induct C.sets (Declared.padded C.test (original k).dom (original k).rel) :=
    Thin.RankTransfer.back M P (original k) (sound (original_proof k) (fun _ e => False.elim e)
      (Thin.model_iff.mpr ⟨M⟩))
  apply Declared.induction g.base
  apply (Descent.restrict_iff g.base _ _).mp
  intro q hq step
  apply old q hq
  intro x ih
  exact step x fun y l => ih y ((Declared.within (subset_internal g k n y l.1)
    (subset_internal g k n x l.2.1)).mpr l.2.2)

end R5HighUp
