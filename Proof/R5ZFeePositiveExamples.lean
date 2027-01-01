import R5ZFeePositiveSplit
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
namespace Sample
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b
variable {p : Bool}

theorem source3 (v : A.bit = Cert.bit (grid p)) : Issuer A 3 2 highRow ∧ A secondRow 3 4 := by
  refine ⟨⟨⟨⟨_,(last v).paid.1⟩,fun ⦃_⦄ k => Nat.lt_succ_iff.mp k.left⟩,last v,by decide⟩,?_⟩
  rw [v,Cert.bit];cases p <;> decide +kernel

theorem fails : ∃ s : Expr, s.val = [1,2,4,9,19,40] ∧ FirstFrom (code s) 2 3 1 4 ∧ Sorted (code s) ∧
    Review s 3 1 4 publicRow ∧ ∀ σ, ¬ RankedHigh (fees σ (code s)) (code s) (priceStop (code s)) 3 1 ∧
      (∀ P, ¬ BilledAt P σ (code s) 3) ∧ (∀ P, ¬ Register P σ (code s)) := by
  obtain ⟨s,e,k,f,t,z,_,_,a,y,w⟩ := negative
  have s0 := relative (s:=s) (by rw [e];rfl)
  obtain ⟨i,u⟩ := source3 k
  refine ⟨s,e,f,a,y,fun σ => ⟨w σ,?_⟩⟩
  have r := impossible s0 (code_order _) z i u σ (by rfl) rfl t (by decide +kernel)
    ⟨2,highRow,by decide +kernel,by rw [k,Cert.bit];decide +kernel⟩
  exact ⟨r,fun P h => r P (h (by decide) (Table.bound z))⟩

theorem succeeds : ∃ s : Expr, s.val = [1,2,4,9,23,19,41] ∧ FirstFrom (code s) 2 3 2 4 ∧
    Review s 3 2 4 publicRow ∧ ∀ σ, RankedHigh (fees σ (code s)) (code s) (priceStop (code s)) 3 2 ∧
      BilledAt (fun _ _ => one) σ (code s) 3 := by
  obtain ⟨s,e,k,f,_,z,_,_,y,w⟩ := positive
  obtain ⟨i,u⟩ := source3 k
  have s0 := relative (s:=s) (by rw [e];rfl)
  exact ⟨s,e,f,y,fun σ => ⟨w σ,merged s0 (code_order _) z i u σ (by rfl) rfl
    (h:=Cert.single 3 0) (by decide +kernel) (by rw [k,Cert.bit];decide +kernel)⟩⟩
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
