import R5ZFeeRelativeExtend
import R5ZFeeRelativeExample
/-! 直接否定相对版 Active.Result。保留原生五前件、存在的试写和任意试写的具体障碍。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}


theorem inherited {B : Table} (b : A.bit = bit extGrid) (o : B.Ordered)
    (rec : ∀ j < 11, records A j = symbol extGrid j) (pre : A.Same B 9) :
    ¬ Inactive B ∧ ¬ Actual B original := by
  have r (i) (t : i < 9) : records B i = symbol extGrid i :=
    (record_eq (pre.symm.match_col t _)).trans (rec _ (by omega))
  have one : records B 6 = [entry 5 (single 5 1)] := by rw [r 6 (by decide)];decide +kernel
  have two : records B (6+1) = mirror 6 5 (single 5 1) := by rw [r _ (by decide)];decide +kernel
  have three : records B (6+2) = [entry (6+1) ground,entry 4 secondRow] := by
    rw [r _ (by decide)];decide +kernel
  apply Active.obstruction o one (by decide) two three (by decide) (by decide)
  · rw [publicAt,← pre (show 5 < 9 by decide),b,bit];decide +kernel
  rw [← pre (show 4 < 9 by decide),b,bit];decide +kernel

theorem counterexample : ∃ s : Expr, s.val = [1,2,4,11,19,31,62,93,102,8,20] ∧
    FirstFrom (code s) 2 2 7 3 ∧ SlotMax (code s) (2+7) 2 publicRow ∧ secondRow < publicRow ∧
    s.val.take 3 = [1,2,4] ∧ publicAt (code s) 2 ∧ ¬ First (code s) 2 7 3 ∧
    (¬ Inactive (code s) ∧ ¬ Actual (code s) original) ∧
    (∃ u v n, ActualTrial s u v 2 7 3 publicRow n) ∧
    (∀ u v n, ActualTrial s u v 2 7 3 publicRow n →
      u.val = [1,2,4,11,19,31,62,93,102,9] ∧ Local (code u) 2 ∧
      ¬ Inactive (code u) ∧ ¬ Early (code u) (code v) 2 7) ∧ ¬ Active.Result s 2 7 3 publicRow := by
  obtain ⟨s,e,b,k⟩ := ext_grid
  obtain ⟨w,t⟩ := first_ext b (by rw [code_n,len,e];rfl) (code_order _) k
  have h : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have a := Relative.actual_trial w t public_lt h (.inl rfl)
  have z : ∀ u v n, ActualTrial s u v 2 7 3 publicRow n → ¬ Inactive (code u) :=
    fun _ _ _ p => (inherited b (code_order _) k p.same).1
  refine ⟨s,e,w,t,public_lt,h,.inl rfl,?_,inherited b (code_order _) k (.refl _ _),a,?_,?_⟩
  · intro f
    have v : (code s) (single 2 3) 2 3 := by rw [b,bit];decide +kernel
    exact (show 3 ≠ 0 by decide) (Active.pre_zero (code_order _) (relative h) f (by decide) v)
  · intro u v n p
    have r := p.old
    rw [e] at r
    have t' := congrArg (fun l => l[9]?) r
    change some 8 = some (n+1) at t'
    have i : n = 7 := Nat.succ.inj (Option.some.inj t').symm
    exact ⟨by rw [p.raised,e,i];rfl,p.left,z _ _ _ p,fun c => z _ _ _ p c.firstNames⟩
  rintro ⟨_,_,u,v,n,p,c,_⟩
  exact z u v n p c.firstNames
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
