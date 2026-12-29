import R5TriTargetEndpoint
import R5TriTargetCofinal
import R5TriTargetBlocks

/-! Endpoints with only the two physical cut lemmas left to supply. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift OmegaY.PTO R5WReselectReview

theorem Cuts.sharp {K : ℕ} (g : Cuts K) (k : 0 < K) :
    b K ≤ mu K 1 ∧ mu K 1 < R (op (F K) 8) ∧ R (op (F K) 8) < R (F K) ∧
    R (F K) < b (K+2) := by
  refine ⟨?_,g.strict k,(g.interval k).2⟩
  cases K with
  | zero => omega
  | succ n => exact one_round n

theorem physical_native (g : ∀ K, 0 < K → Cuts K) : Native := by
  apply native_of_closure
  exact fun n => ⟨n+1,_,Nat.lt_succ_self n,(g _ (by omega)).closure,complete_root _ (by omega)⟩

/-- Full no-extraction weak-magma order and two native strict initial segments. -/
theorem target (g : ∀ K, 0 < K → Cuts K) :
    omegaType = R (fromLimit 0 [3,0,1,1,1]) ∧
    R (fromLimit 0 [3,0,1,1,1]) = rho3211 R5WEquality.wellOrder ∧ Native :=
  ⟨physical g,(physical g).symm.trans R5WEquality.equality,physical_native g⟩

theorem from_blocks (g : ∀ K, 0 < K → Blocks K) :
    omegaType = R (fromLimit 0 [3,0,1,1,1]) ∧
    R (fromLimit 0 [3,0,1,1,1]) = rho3211 R5WEquality.wellOrder ∧ Native :=
  target fun K k => (g K k).cuts

theorem actual (g : ∀ K, 0 < K → Actions K) :
    omegaType = R (fromLimit 0 [3,0,1,1,1]) ∧
    R (fromLimit 0 [3,0,1,1,1]) = rho3211 R5WEquality.wellOrder ∧ Native :=
  target fun K k => (g K k).cuts

end R5TriTarget
