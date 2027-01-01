import R5ZChainArmsBook

/-! 只用 C[4] 的最后一对头就能造任意长、覆盖整个活动区的普通链。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open R5ZChain.HZY
open R5ZChain.HZY.Zero (Aligned)
open OmegaY.Normalization.Scale (Table)
open R5Series (board wt)
open R5PointAnchor (code child)
open R5TriProbe (R)
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search
open Ordinal
open WeakE (Segment)
variable {T : Table} {p : Rates} {F : Table → Rates → Prop} {x : ℕ}

theorem four : ∃ X, Actual X (child C 4) 4 ∧ Route X guardPrice 4 3 := by
  obtain ⟨X,e,h,_⟩ := start
  have d : Actual X (child C 5) 5 := by
    refine ⟨e,h,?_⟩
    rw [e,Cap.grow 4,Expr.columns];exact (Zero.starts 1).trans (List.prefix_append _ _)
  obtain ⟨Y,t,u,_,v⟩ := pop d (by decide)
  have y : Y.val = Cap.prefixB 4 := by
    apply Raw.Scope.cols_inj;apply List.ext_getElem?;intro i
    have f := u.chain.1
    rcases le_or_gt i 4 with a|a
    · rw [v i a,e,Cap.grow 4,Expr.columns,List.getElem?_append_left (by rw [Cap.size];omega)]
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [Cap.size];omega)]
  exact ⟨Y,⟨y,u.chain,u.pre⟩,weaken (.single (cap_head y (by decide : 3 < 4)))
    (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le⟩

theorem any_width (l : 3 ≤ x) : ∃ Y t, Actual Y t x ∧ R t < R (child C 4) := by
  obtain ⟨X,h,j⟩ := four
  rcases l.eq_or_lt with rfl|b
  · obtain ⟨Y,t,d,z,_⟩ := pop h (by decide);exact ⟨Y,t,d,z⟩
  obtain ⟨Y,t,d,z,_⟩ := advance h (by decide) (by decide) j (x-4)
  rw [show 4+(x-4+1)*(4-3)-1 = x by omega] at d;exact ⟨Y,t,d,z⟩

theorem at_four (e : T.n = x+3) (l : 3 ≤ x) (f : Schedule T (strip x)) : wt 4 T < R (child C 4) := by
  obtain ⟨Y,t,d,g⟩ := any_width l
  refine (price f (initial_graph d.chain) d.chain.2.1 d.same ?_).trans_lt g
  rw [Aligned,Zero.Frame,← d.same,d.chain.1];exact ⟨⟨by omega,by omega,d.pre⟩,by omega⟩

theorem below_four (m : ℕ → ℕ)
    (f : ∀ n, Schedule (board (point (n+1) (m n))) (strip (size (n+1) (m n)))) :
    OmegaY.PTO.rho (R5ZChain.branch 0 0) ≤ R (child C 4) := by
  rw [← cofinal m (fun _ => 0)]
  apply Ordinal.iSup_le;intro n
  exact ((third_lt _ _ _).1.trans (at_four (by rw [width];unfold locX size;omega)
    (by unfold size;omega) (f n))).le

theorem under_five (m : ℕ → ℕ)
    (f : ∀ n, Schedule (board (point (n+1) (m n))) (strip (size (n+1) (m n)))) :
    OmegaY.PTO.rho (R5ZChain.branch 0 0) < R (child C 5) :=
  (below_four m f).trans_lt (R5PointAnchor.increasing Cap.active (by decide))
end R5ZChainArms
