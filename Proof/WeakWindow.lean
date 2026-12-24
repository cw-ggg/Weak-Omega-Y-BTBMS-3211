import StackE
import OneYTruth.OmegaPTO.Bounds

/-! For weak magma without extraction, the target of the simulation is the
    strict initial segment rank on generated expressions, not tree height. -/
set_option autoImplicit false
namespace WeakE
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw OmegaY.PTO Ordinal

abbrev Segment := {x : Expr // Generated x ∧ (ExprLt x E ∨ x = E)}
def prior (x y : Segment) := ExprLt x.val y.val
def topPoint : Segment := ⟨E, generatedE, .inr rfl⟩
def first : Segment := ⟨En 0, generatedEn 0, .inl (En_lt_E 0)⟩
def stack : Segment := ⟨F, generatedF, .inl (_root_.trans F_lt_En0 (En_lt_E 0))⟩
def layer (D : Nat) : Segment := ⟨Fn D, generatedFn D,
  .inl (_root_.trans (Fn_lt_F D) (_root_.trans F_lt_En0 (En_lt_E 0)))⟩

/-- The paper proof must supply an actual covering expression for the seed
    below the designated layer and lower it for every source child. -/
structure Simulation (D : Nat) extends Labeling prior where
  seedBelow : ∃ x, prior x (layer D) ∧ label (root D) x

variable [IsWellOrder Segment prior]
noncomputable def rank (x : Segment) := typein prior x

theorem interval (D : Nat) : rank (layer D) < rank (layer (D+1)) ∧
    rank (layer (D+1)) < rank stack ∧ rank stack < rank first ∧ rank first < rank topPoint := by
  unfold rank
  simp only [typein_lt_typein]
  exact ⟨Fn_lt_succ D, Fn_lt_F _, F_lt_En0, En_lt_E 0⟩

theorem seed_bound {D : Nat} (sim : Simulation D) : b D < rank (layer D) := by
  obtain ⟨x,h,c⟩ := sim.seedBelow
  exact (sim.toLabeling.bound c).trans_lt ((typein_lt_typein prior).mpr h)

/-- A family of simulations is sufficient. No common bound on D is used. -/
theorem weak_window (cover : ∀ D : Nat, 0 < D → Nonempty (Simulation D)) :
    omegaType ≤ rank stack ∧ rank stack < rank first ∧ rank first < rank topPoint := by
  refine ⟨(seeds_cofinal 1).2 ?_, (interval 0).2.2⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨sim⟩ := cover (n+1) (Nat.succ_pos _)
  exact ((seed_bound sim).trans (interval n).2.1).le

theorem strict_of_simulation (cover : ∀ D : Nat, 0 < D → Nonempty (Simulation D)) :
    omegaType < rank topPoint := by
  obtain ⟨a,b',c⟩ := weak_window cover
  exact (a.trans_lt b').trans c

#print axioms interval
#print axioms seed_bound
#print axioms weak_window
#print axioms strict_of_simulation
end WeakE
