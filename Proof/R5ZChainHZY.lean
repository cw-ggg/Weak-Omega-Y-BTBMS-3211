import R5ZChainHZYEdge

/-! 结论入口。两个无条件的共下界及两个注明前提的跨侧推论。 -/
set_option autoImplicit false
namespace R5ZChain.HZY
open R5TriProbe (R)
open R5PointAnchor (child)
open OmegaY.PTO (rho)
open R5ZChain.RankBridge (pair)
open OmegaY.Normalization
noncomputable section

theorem bridge : R5Translator.EqualRank [1,3,4,2,5,8,10,4,5,5] Roof.X.val.val ∧
    (∀ n, R5Translator.EqualRank (pair (n+1)).1 (child Roof.X n).val.val) ∧
    R A < R Roof.X ∧ R Roof.X < R D ∧ R D < R C ∧ R C < R (child K 1) ∧
    R (child K 1) < R K ∧ R K < R U ∧ R Roof.X < rho Roof.high ∧
    rho Roof.high < rho (branch 0 0) ∧ rho (branch 0 0) < rho pen ∧ rho pen < rho (left 0) ∧
    rho (left 0) < rho (smallNode 0) ∧ rho (smallNode 0) < rho (right 0) ∧
    rho (right 0) < rho (branch 0 1) := by
  obtain ⟨_,a,b,c,d⟩ := order
  exact ⟨⟨_,_,Roof.word,rfl,Roof.equal⟩,Roof.matched,Roof.base_lt,Roof.under_D,a,b,c,d,Roof.below,
    Roof.high_lt 0 0,pen_order.1,pen_order.2,(windows 0).2⟩

theorem from_leaf (h : Bridge.ry (Bridge.read (left 0).val) ≤ R C) :
    rho (left 0) < R (child K 1) ∧ rho (left 0) < R K ∧ rho (left 0) < R U := by
  have m := (transfer.mp h).trans_lt cap_lt_first
  have n := m.trans order.2.2.2.1
  exact ⟨m,n,n.trans order.2.2.2.2⟩

theorem from_third (h : R5Translator.EqualRank (candidate 0 0) K.val.val) :
    rho (left 0) < R K ∧ R K < rho (OmegaY.PTO.child (right 0) 1) ∧ R K < rho (right 0) := by
  obtain ⟨v,x,e,f,g⟩ := h
  obtain rfl : x = K := Subtype.ext (Subtype.ext f)
  obtain rfl : v = smallNode 0 := Subtype.ext (Subtype.ext (e.trans (small_eq 0).symm))
  rw [← g];exact ⟨(windows 0).2.1,Edge.gap 0 0,(windows 0).2.2.1⟩

theorem strips (n k : ℕ) (h : k ≤ 1) {s : OmegaY.Expansion.Dynamics.GeneratedExpr}
    (e : Local (ordinary 0 n) s) :
    Test (slice n k h) (ordinary 0 n) s (1 :: (slice n k h).val.val.drop 4) := by
  obtain ⟨w,f,b⟩ := RankBridge.branch_tail 0 n
  have v : (slice n k h).val.val = RankBridge.head 0 ++ (w ++ [endVal 0 n+2+k]) := by
    rw [slice_word,f,List.append_assoc]
  have a := test e (RankBridge.ordinary_limitE 0 n) v (by
    rw [List.forall_mem_append];exact ⟨b,by have := end_bound 0 n;simp;omega⟩)
  rw [v];exact a

theorem from_strips
    (a : ∀ i, ∃ n s, i ≤ n ∧ Local (ordinary 0 n) s ∧ (1 :: (left n).val.val.drop 4) < digits s)
    (b : ∀ i, ∃ n s, i ≤ n ∧ Local (ordinary 0 n) s ∧ digits s < (1 :: (right n).val.val.drop 4)) :
    R5Translator.EqualRank (word 0) U.val.val := by
  apply (double_cut 0).mpr
  constructor
  · intro i
    obtain ⟨n,s,l,t,m⟩ := a i
    exact ⟨n,((branch_inc 0).monotone l).trans_lt ((windows n).1.trans
      ((strips n 0 (by decide) t).lower.mpr m))⟩
  intro i
  obtain ⟨n,s,l,t,m⟩ := b i
  exact ⟨n+1,((ordinary_inc 0).monotone l).trans_lt
    (((strips n 1 le_rfl t).upper.mpr m).trans (windows n).2.2.2)⟩
end
end R5ZChain.HZY
