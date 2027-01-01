import R5ZFeeHeadRoots
/-! §10.5–10.6 的高位星号试写。高位条件由实际返回根超过第二条行表达。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {q d i j t : ℕ} {g h H P G : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus plus' : ℕ → Prop} {s s' : ℕ → Material γ β ν}
  {stop stop' : ℕ → ℕ} {C D : Cash (Packet γ β ν)}

theorem high_trial {word : Expr} (first : First (code word) q d j)
    (top : SlotMax (code word) (q+d) q g) (fee : secondRow < g)
    (head : word.val.take 3 = [1,2,4]) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      Still (code u) (code v) q d ∧ Anchors (code u) ∧ Anchors (code v) ∧
      (publicAt (code u) q → 0 < (pathGap (code v) q d).length) ∧
      positionOf (code v) z = positionOf (code u) q + (pathGap (code v) q d).length ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (plus plus' : ℕ → Prop) (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ)
          (C D : Cash (Packet γ β ν)),
        PiecesAt (code u) (code v) q d g plus plus' s s' stop stop' →
        Admissible (code u) (sheet plus s) C → Admissible (code v) (sheet plus' s') D →
        TipTables (code v) plus' s' → (∀ i, Legal (s' i)) →
        HeadTrial (code u) (code v) q d
          (book (code u) (sheet plus s) C) (book (code v) (sheet plus' s') D) stop stop' := by
  obtain ⟨high,q0⟩ := (relative head).at_public (code_order _) top.bit fee
  obtain ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,y,k,z,p⟩ :=
    relative_trial (γ:=γ) (β:=β) (ν:=ν) first top q0 (fun _ => high) head
  refine ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,fun actual => path_gap_pos w su q0 actual high,
    position_root w,y,k,z,?_⟩
  intro plus plus' s s' stop stop' C D issued ad ad' tips legal
  have paid := ranked w su (code_order u) q0 high (p _ _ _ _ _ _ _ _ issued ad ad') issued.siblings ad' tips legal
  exact ⟨paid,paid.directions w b,paid.roots w b su (code_order u) high,paid.heads_list b⟩
end
end R5Z.Failure.FeeStar
