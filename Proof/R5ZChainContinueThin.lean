import R5ZChainContinueSeam

/-! 每个被选中的收据只需支付高切的零份，且支号仅须无界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChain.HZY.Payment
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {i j k a : ℕ} {z t : Cut}

abbrev floorPoint (i k : ℕ) := OmegaY.PTO.child (terminal 0 i k) 0

theorem below (i k : ℕ) : rho (OmegaY.PTO.child (row 0 (i+1)) k) ≤ rho (floorPoint i k) := by
  obtain ⟨b,r⟩ := end_at 0 i k
  have c : Segment.Closed (board (row 0 (i+1))) 7 := (active 0 i).1
  have m : 7+1 < (board (row 0 (i+1))).n := (active 0 i).2
  have e := Zero.endpoint r
  have u : (board (OmegaY.PTO.child (row 0 (i+1)) k)).n ≤ b ∧
      (board (terminal 0 i k)).take (board (OmegaY.PTO.child (row 0 (i+1)) k)).n =
        board (OmegaY.PTO.child (row 0 (i+1)) k) := by
    generalize terminal 0 i k = v at r ⊢
    have w := r.data.2.1
    cases r with
    | stop => omega
    | run _ z f _ _ h =>
      obtain ⟨d,v⟩ := branch_prefix c m k
      obtain ⟨l,p⟩ := h.keep f (by omega) d
      exact ⟨by omega,p.trans v⟩
  rw [floorPoint,← core,← core,R5Series.native _ e.1 e.2,term_zero]
  have p := monotone (R5ZChainContinue.truncate (T:=(board (terminal 0 i k)).take b)
    (Nat.zero_le (board (OmegaY.PTO.child (row 0 (i+1)) k)).n) (by rw [take_n,e.1];have := u.1;omega)) le_rfl
  rwa [take_take _ u.1,u.2] at p

theorem floor_lt (i k : ℕ) : rho (floorPoint i k) < rho (gate 0 i k) := by
  obtain ⟨b,r⟩ := end_at 0 i k
  have e := Zero.endpoint r
  rw [floorPoint,gate,← core,← core,R5Series.native _ e.1 e.2,R5Series.native _ e.1 e.2]
  have h := wt_take (Nat.zero_le (border b 5 0)) (A:=term e.2 1)
    (by rw [term_n];exact border_strict e.2.left (by decide))
  rwa [term_head] at h

def Thin (i j : ℕ) := ∀ l, ∃ k, l ≤ k ∧ ∃ z : Cut, R z < R (child C (j+4)) ∧
    Receipt 0 i j k z ∧ rho (floorPoint i k) ≤ R z

theorem High_thin (h : High 0) (r : Reserve 0 i j) : Thin i j := by
  intro l
  obtain ⟨_,_,_,_,z,_,_,v,u,_⟩ := Zero.positive r.2 l
  exact ⟨l,le_rfl,z,v,u,(floor_lt i l).le.trans (h i j r l z v u)⟩

theorem Thin.bound (h : Thin i j) : rho (row 0 (i+1)) ≤ R (child C (j+4)) := by
  apply (OmegaY.PTO.first_cofinal _ (nonempty _ (active 0 i).2)).2
  rintro _ ⟨l,rfl⟩
  obtain ⟨k,m,z,v,_,r⟩ := h l
  exact Order.succ_le_iff.mpr (((OmegaY.PTO.child_mono _ m).trans (below i k)).trans_lt (r.trans_lt v))
end
end R5ZChainContinue
