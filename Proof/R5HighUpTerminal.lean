import R5HighUpFirst
import R5HighUpProject
import R5HighCutsACA
import R5HighAuxPack

/-! 把唯一未消去的模型障碍定位在 Tall 旧部，降列的值为实际终词码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer SetTree.Build.Relative
noncomputable section
variable {K r p n : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r p N R O} {S : Signature K r p}

/-- 数域为此 HeadData 的旧自然数，图须确为旧集。 -/
def Falling {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V) (k n : ℕ) : Prop :=
  ∃ a, OldReals H a ∧ Descent.Path (Eliminate.relation H) (falls k n (Eliminate.relation H)) a

omit [Nonempty N] in
theorem oldBack {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {W : ℕ → N → N → Prop} {A : (N → Prop) → Prop} (P : Placement H W A)
    (k n : ℕ) (no : ¬ Falling H k n) :
    Induct A (Declared.padded W (restricted k n).dom (restricted k n).rel) := by
  letI : Nonempty (Num V) := ⟨(BareNumbers.numbers H).zero⟩
  have m := OldReals.aca H
  apply P.liftOld
  exact Readback.minima m (Declared.induction m (project k n m no))

/-- 两种背景在同一固定签名上分支。 -/
theorem inductionFrom (S : Signature K r p) (k n : ℕ)
    (cut : ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
      (C : Frame K r p N R O) (g : Good C S) (D : SetTree.Arithmetic C.test C.sets),
      Tall D → ¬ Falling ((oldClass g D).head g) k n) : InductionIn S (restricted k n) := by
  intro N R O _ _ _ _ C g
  obtain ⟨D⟩ := g.arithmetic
  rcases dichotomy D with h|⟨a,h⟩
  · exact oldBack (((oldClass g D).inside g).placement g) k n (cut C g D h)
  exact firstInduct g h k n

/-- 若目标严格号失败，每一套预先指定的有限行程序都有真实的旧部反例。
程序行数包含第一表、纯空、R₁、n+2 张正高表和 R₂，另有第零行。 -/
theorem obstruction (P : R5HighAux.Program K (n+6))
    (fail : ¬ R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    ∃ (N R O : Type) (_ : Nonempty N) (_ : Nonempty R) (_ : Nonempty O) (_ : LinearOrder O)
      (C : Frame K (n+7) 2 N R O) (g : Good C (R5HighAux.laws P))
      (D : SetTree.Arithmetic C.test C.sets),
      Tall D ∧ Falling ((oldClass g D).head g) (K+1) n := by
  by_contra h
  apply fail
  apply upper (S:=R5HighAux.laws P)
  apply inductionFrom
  intro N R O u v w l C g D t f
  exact h ⟨N,R,O,u,v,w,l,C,g,D,t,f⟩

end
end R5HighUp
