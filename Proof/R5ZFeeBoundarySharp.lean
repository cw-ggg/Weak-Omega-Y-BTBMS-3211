import R5ZFeeBoundaryTie
/-! 在自动通过界的等号处，整表和每份升一左表都可破坏同列树序。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tie
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer Cert
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section

variable {s u v : Expr} {n : ℕ}

theorem raised_bad (r : ∀ j < 8, records (code s) j = symbol grid j)
    (t : ActualTrial s u v 5 1 6 (Cert.single 5 0) n) : ¬ TreeOrder (code u) := by
  have rr (i) (l : i < 6) : records (code u) i = symbol grid i :=
    (records_before t.same l).symm.trans (r _ (by omega))
  have e : col (code u) 3 = col (code u) (3+2) :=
    record_same (by rw [rr _ (by decide),rr _ (by decide)];rfl)
  have a : (code u).Return 3 (3+2) := by intro g i _;rw [e]
  obtain ⟨_,pk,y,b⟩ := t.certificate
  have z := virtual_smaller y
  rw [← records_before (b.trans y.start.symm) (Nat.lt_succ_self _),r _ (by decide)] at z
  have f : (code u).Over 3 2 4 := by
    refine (over_iff (code_order _) a (by decide)).mpr ⟨by decide,by rw [t.width];decide,by intros;omega,?_⟩
    rw [rr _ (by decide)]
    exact lt_of_eq_of_lt (by decide +kernel : (symbol grid 4).map (moved 3 2) = symbol grid 6) z
  exact fun c => (closed_iff (code_order _)).mpr c (by decide) e ⟨_,pk.bit⟩ f

theorem sharp : ∃ s : Expr, s.val = [1,2,4,8,16,8,16,33] ∧ s.val.take 3 = [1,2,4] ∧
    FirstFrom (code s) 2 5 1 6 ∧ SlotMax (code s) (5+1) 5 (Cert.single 5 0) ∧
    secondRow < Cert.single 5 0 ∧ publicAt (code s) 5 ∧ (code s).Over 3 2 5 ∧
    ¬ Edge (code s) 5 1 7 ∧ ¬ TreeOrder (code s) ∧
    (∃ u v n, ActualTrial s u v 5 1 6 (Cert.single 5 0) n) ∧
    ∀ u v n, ActualTrial s u v 5 1 6 (Cert.single 5 0) n → ¬ TreeOrder (code u) := by
  obtain ⟨s,e,b,r⟩ := real
  have o := code_order s
  have l : (code s).n = 8 := by rw [code_n,len,e];rfl
  have a : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have w := first b o l r
  have z := (has (entry 5 (Cert.single 5 0))).mp (show entry 5 (Cert.single 5 0) ∈ records (code s) (5+1)
      by rw [r _ (by decide)];decide +kernel)
  have top : SlotMax (code s) (5+1) 5 (Cert.single 5 0) := ⟨z.bit,fun ⦃_⦄ h => z.top h⟩
  have p : publicAt (code s) 5 := .inr (by rw [b,Cert.bit];decide +kernel)
  have f : (code s).Over 3 2 5 := by
    refine (over_iff o (link b (i:=3) (j:=3+2) (by decide +kernel)) (by decide)).mpr
      ⟨by decide,by omega,?_,?_⟩
    · intro i u v;obtain rfl : i = 4 := by omega
      rw [r _ (by decide),r _ (by decide)];decide +kernel
    rw [r _ (by decide),r _ (by decide)];decide +kernel
  have eq : col (code s) 3 = col (code s) (3+2) := record_same (by rw [r _ (by decide),r _ (by decide)];rfl)
  have bad : ¬ Edge (code s) 5 1 7 := fun c => (edge_iff o w top.bit p).mp c (by decide) eq
    ⟨ground,by rw [b,Cert.bit];decide +kernel⟩ le_rfl f
  exact ⟨s,e,a,w,top,by decide,p,f,bad,fun t => bad ((split o w top.bit p).mp t).1,
    Relative.actual_trial w top (by decide) a p,fun _ _ _ => raised_bad r⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tie
