import R5ZChainLong
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Path
open R5PointAnchor (child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5WEqualityWindow (atTerm termRank)
open R5ZCheck.Chain (actual)
open Ordinal
variable {x : Cut} {ds : List ℕ} {e : ℕ}

theorem at_most (h : x.val.val = R5ZCheck.Chain.ordinary ds e) (bs : List ℕ) (b : bs.length ≤ e) :
    R (step x bs) ≤ R x := by
  induction bs generalizing ds e x with
  | nil => exact le_rfl
  | cons i bs ih =>
    cases e with
    | zero => simp at b
    | succ e =>
      exact (ih (actual x ds e i h) (by simpa using b)).trans (R5PointAnchor.smaller (active h).ne i).le

theorem arbitrarily_high (h : x.val.val = R5ZCheck.Chain.ordinary ds e) (r m : ℕ)
    (b : r ≤ e) {o : Ordinal.{0}} (a : o < R x) :
    ∃ bs : List ℕ, bs.length = r ∧ (∀ i ∈ bs, m ≤ i) ∧ o < R (step x bs) := by
  induction r generalizing ds e x with
  | zero => exact ⟨[],rfl,by simp,a⟩
  | succ r ih =>
    cases e with
    | zero => omega
    | succ e =>
      rw [R5PointAnchor.rank_limit (active h),Ordinal.lt_iSup_iff] at a
      obtain ⟨n,z⟩ := a
      have u := z.trans_le ((R5PointAnchor.increasing (active h)).monotone (le_max_left n m))
      obtain ⟨bs,l,w,k⟩ := ih (actual x ds e (max n m) h) (by omega) u
      refine ⟨max n m :: bs,by simp [l],?_,k⟩
      intro i j;rcases List.mem_cons.mp j with rfl|t
      · exact le_max_right _ _
      exact w _ t

abbrev Tails (r m : ℕ) := { bs : List ℕ // bs.length = r ∧ ∀ i ∈ bs, m ≤ i }

theorem depth_limit (d r m : ℕ) (b : r ≤ d+1) :
    (⨆ bs : Tails r m, R (step (atTerm d) bs.val)) = termRank d := by
  rw [← R5TriProbe.at_term]
  apply le_antisymm (Ordinal.iSup_le fun bs => at_most (exact_term d) _ (bs.property.1.trans_le b))
  apply le_of_forall_lt;intro o a
  obtain ⟨bs,l,w,k⟩ := arbitrarily_high (exact_term d) r m b a
  exact k.trans_le (Ordinal.le_iSup _ (⟨bs,l,w⟩ : Tails r m))

theorem positive (d r m : ℕ) (b : r < d+1) (bs : Tails (r+1) m) :
    R (step (atTerm d) bs.val) < termRank d := by
  obtain ⟨bs,l,_⟩ := bs
  cases bs with
  | nil => simp at l
  | cons i bs =>
    rw [← R5TriProbe.at_term]
    exact (at_most (raw d i) bs (by simp at l;omega)).trans_lt (R5PointAnchor.smaller (ord_live d).ne i)
end Path
end
end R5ZChain
