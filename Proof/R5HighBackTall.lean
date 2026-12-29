import R5HighBackCases
import R5HighUpTerminal

/-! 将旧部的实际终词降列与背景中作为表参数的构造实数等同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer SetTree.Build.Relative R5HighUp
variable {K r p : ℕ} {N R O U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {C : Frame K r p N R O} {D : SetTree.Arithmetic C.test C.sets}
  {W : ℕ → N → N → Prop} {A : (N → Prop) → Prop}

theorem terminal_iff (P : Placement H W A) (k n : ℕ) (x : N) :
    terminal k n (Eliminate.relation H) (P.e x) ↔ terminal k n W x := by
  unfold terminal
  rw [← P.e.exists_congr_right]
  simp only [P.agree_dom,P.agree]

theorem falls_iff (P : Placement H W A) (k n : ℕ) (x y : N) :
    falls k n (Eliminate.relation H) (P.e x) (P.e y) ↔ falls k n W x y := by
  simp only [falls,terminal_iff,P.agree]

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] {S : Signature K r p}

theorem falling_iff (g : Good C S) (h : Tall D) (k n : ℕ) :
    Falling ((oldClass g D).head g) k n ↔
      ∃ s : SetTree.Obj D, SetTree.Build.L s ∧
        (∀ z, SetTree.mem z s → SetTree.mem z (SetTree.omega D)) ∧
        Descent.Path C.test (falls k n C.test) (fun i => SetTree.mem (SetTree.num D i) s) := by
  let G := (oldClass g D).inside g
  let P := G.placement g
  constructor
  · rintro ⟨a,ha,p⟩
    obtain ⟨s,b,c,e⟩ := (real_iff G a).mp ha
    refine ⟨s,(oldRange g h s).mpr b,c,?_⟩
    exact (path_iff P (falls_iff P k n) (a:=a) (fun i => (e i).symm)).mp p
  rintro ⟨s,b,c,p⟩
  let a := fun i => SetTree.mem (SetTree.num D (G.e.symm i)) s
  have e (i) : a (G.e i) ↔ SetTree.mem (SetTree.num D i) s := by simp [a]
  refine ⟨a,(real_iff G a).mpr ⟨s,(oldRange g h s).mp b,c,fun i => (e i).symm⟩,?_⟩
  exact (path_iff P (falls_iff P k n) (a:=a) e).mpr p

#print axioms terminal_iff
#print axioms falls_iff
#print axioms falling_iff
end R5HighBack
