import R5ZFeeQuoteTrial
/-! 原词压名后的精确余列与同一星号试写对上的直接头、实费及付款父字。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {q d j : ℕ} {g : Addr} {word : Expr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {K : ℕ → Packet γ β ν}

theorem joint_high (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
    (k : RawChecks (code word) q d j K)
    (pay : DueOld (code word) q (q+d) → Route (priceBook (code word) K) (code word) q (q+d)) :
    let z := q+d
    (∀ cut, RankedHigh (priceBook (code word) K) (code word) cut q d) ∧
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      Still (code u) (code v) q d ∧ Anchors (code u) ∧ Anchors (code v) ∧
      publicAt (code u) q ∧ 0 < (pathGap (code v) q d).length ∧
      positionOf (code v) z = positionOf (code u) q + (pathGap (code v) q d).length ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (U V : ℕ → Packet γ β ν) (stop stop' : ℕ → ℕ), QuoteTrial (code u) (code v) q d g U V stop stop' →
        HeadTrial (code u) (code v) q d (priceBook (code u) U) (priceBook (code v) V) stop stop' := by
  refine ⟨original_high head first top fee use k pay,?_⟩
  obtain ⟨high,q0⟩ := (relative head).at_public (code_order _) top.bit fee
  obtain ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,y,h,p,z,m,test⟩ :=
    high_trial (γ:=γ) (β:=β) (ν:=ν) first top fee head
  have len : (word.val.take (q+d)).length = q+d := by
    have e := Table.bound top.bit
    rw [code_n] at e
    change q+d < word.val.length at e
    rw [List.length_take,min_eq_left e.le]
  have src := code_front a (List.take_append_drop (q+d) word.val).symm
  rw [len] at src
  have u0 : publicAt (code u) q := use.imp_right (fun i => (src w.last.earlier).mpr i)
  refine ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,u0,y u0,h,p,z,m,?_⟩
  intro U V stop stop' quoted
  exact test _ _ _ _ stop stop' _ _ (quoted.pieces w b c su (code_order u) q0 high)
    (empty_ok _ _) (empty_ok _ _) quoted.right.tables quoted.right.legal
end
end R5Z.Failure.FeeStar
