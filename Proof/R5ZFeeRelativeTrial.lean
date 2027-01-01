import R5ZFeeNamedMove
/-! 1,2,4 数字相对头上的公用星号试写。真实付款父字首差与收费列移号取同一对词。 -/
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

theorem relative_trial {word : Expr} (first : First (code word) q d j)
    (top : SlotMax (code word) (q+d) q g) (q0 : 2 ≤ q) (e : q = 2 → publicRow ≤ g)
    (head : word.val.take 3 = [1,2,4]) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      Still (code u) (code v) q d ∧ Anchors (code u) ∧ Anchors (code v) ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (plus plus' : ℕ → Prop) (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ)
          (C D : Cash (Packet γ β ν)),
        PiecesAt (code u) (code v) q d g plus plus' s s' stop stop' →
        Admissible (code u) (sheet plus s) C → Admissible (code v) (sheet plus' s') D →
        Served (code u) (code v) q d (PacketMap.packet q d)
          (book (code u) (sheet plus s) C) (book (code v) (sheet plus' s') D) stop stop' := by
  obtain ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,y,k,z,p⟩ :=
    public_trial (γ:=γ) (β:=β) (ν:=ν) first top q0 (relative head)
  refine ⟨u,v,n,t,a,l,r,b,c,w,f,su,sv,y,k,z,?_⟩
  intro plus plus' s s' stop stop' C D issued ad ad'
  exact served w q0 e b c su issued.siblings ad' (p _ _ _ _ _ _ _ _ issued ad ad').1
end
end R5Z.Failure.FeeStar
