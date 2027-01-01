import R5ZChainStopSeek

/-! 在固定阈值内，已经越过的截尾以前的列不再改变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
variable {T U V : Table} {p r d i j f n : ℕ} {g : Addr} {κ : Ordinal.{0}}
  {s t x y z : Cut} {c : TBMS.Native.Column}

theorem keep (k : Reach 4 U T) (v : d ≤ T.n) (h : wt 4 (T.take d) ≤ wt 4 U) :
    d ≤ U.n ∧ U.take d = T.take d := by
  induction k with
  | refl => exact ⟨v,rfl⟩
  | @tail A B k e ih =>
    have m : d ≤ A.n ∧ A.take d = B.take d := by
      cases e with
      | @take _ p w a =>
        have b : d ≤ p := by
          by_contra! m
          rw [take_long (by omega : B.n ≤ d)] at h
          exact h.not_gt ((monotone k le_rfl).trans_lt (lt_wt (.take w a)))
        exact ⟨by rw [take_n];omega,take_take _ b⟩
      | @copy _ _ p g a n w q l s u =>
        rw [term_eq q s u]
        have b : d ≤ p := by
          by_contra! m
          rw [take_long (by omega : B.n ≤ d)] at h
          exact h.not_gt ((monotone k le_rfl).trans_lt (lt_wt (.copy w q l s u)))
        exact ⟨by rw [term_n];exact b.trans (border_ge _ _ _),term_cut _ _ b⟩
    obtain ⟨z,f⟩ := ih m.1 (by rw [m.2];exact h)
    exact ⟨z,f.trans m.2⟩

theorem later (q : T.Peak p g r) (h : Reach 4 U (term q (n+1)))
    (k : wt 4 (term q n) < wt 4 U) :
    border p r n < U.n ∧ U.take (border p r n) = term q n := by
  have m := keep (d:=border p r n) h
    (by rw [term_n];exact border_mono _ _ (Nat.le_succ _)) (by rw [term_head];exact k.le)
  rw [term_head] at m
  refine ⟨m.1.lt_of_ne ?_,m.2⟩
  intro e
  rw [take_long e.ge] at m
  exact k.ne (congrArg _ m.2.symm)

theorem from_stop (b : Stop r d T s c f x t) (o : Sources T) (l : 4 ≤ r)
    (orig : Origin (R t) (T.take (r+1))) : ∃ U, Reach 4 U T ∧ Seam (R t) U ∧ R t < wt 4 U :=
  seek o ⟨l,b.grove,orig⟩ b.over

theorem step_lt {c : TBMS.Native.Column} (u : code s = rowCode j (priorCol j c y n) y)
    (v : code t = rowCode j (priorCol j c y (n+1)) y) : R s < R t := by
  rw [next_col] at v
  obtain ⟨z,g,l⟩ := previous v
  rwa [R5PointAnchor.code_inj (u.trans g.symm)]

variable {q : T.Peak p (bare 4 1) 4}

theorem prior_paid (b : Failure i j q y n t) : wt 4 (term q n) < R t := by
  obtain ⟨s,v,h⟩ := b.before n le_rfl
  exact h.trans_lt (step_lt (v.trans (expose _ _ _ _)) (b.word.trans (expose _ _ _ _)))

theorem between (u : place i T) (w : T.n = p+1) (l : wt 4 (term q n) ≤ κ)
    (h : κ < wt 4 (term q (n+1))) :
    ∃ U, Reach 4 U (term q (n+1)) ∧ Seam κ U ∧ κ < wt 4 U ∧
      border p 4 n < U.n ∧ U.take (border p 4 n) = term q n := by
  have s := next_origin q w le_rfl (of_forest ((forest u).step (.take w q.left))) l
  obtain ⟨U,m,b,k⟩ := seek (sources ((path_four u).head (term_step q w le_rfl _))) s h
  exact ⟨_,m,b,k,later q m (l.trans_lt k)⟩

theorem ticket (b : Failure i j q y n t) :
    ∃ U, Reach 4 U (term q (n+1)) ∧ Seam (R t) U ∧
      U.take (border p 4 n) = term q n ∧ border p 4 n < U.n ∧
      convert (R y) < R t ∧ R t < wt 4 U ∧ wt 4 U < convert (Order.succ (R y)) ∧ ¬ Chart U := by
  obtain ⟨U,m,v,k,l,e⟩ := between b.atRow b.last (prior_paid b).le b.deficit
  obtain ⟨a,_,h⟩ := ticket_gap b
  have u := (monotone m le_rfl).trans_lt h
  exact ⟨_,m,v,e,l,a,k,u,fun d => not_chart (a.trans k) u d rfl⟩
end R5ZChainStop
