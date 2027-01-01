import R5ZChainBillChart

/-! 极限输入由同一末峰的内切给出。后继输入恰是高切回四。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {T V : Table} {p i j d e : ℕ} {α β : Ordinal.{0}}

theorem normal : Order.IsNormal convert := by
  refine ⟨strict,?_⟩
  intro α l b ub
  rcases lt_or_ge α (rho (left 0)) with h|h
  · obtain ⟨T,g,rfl⟩ := chart_range.mpr h
    rw [g.value]
    obtain ⟨i,t⟩ := g
    have k : 5 < T.n := by
      by_contra! v;exact (Ordinal.isSuccLimit_iff.mp l).1 (wt_empty v)
    rcases (forest t).split k with ⟨p,w,q,_⟩|⟨a,h,p,q,w,o,_⟩
    · have y := l.succ_lt (lt_wt (Edge.take w q.left))
      exact (y.ne (blocked w q (by decide) q.left).symm).elim
    rw [wt_limit q w (by omega : 4 ≤ p)];apply Ordinal.iSup_le;intro n
    have step := term_step q w o n
    exact ub ⟨_,lt_wt step,(Chart.value ⟨_,t.head step⟩)⟩
  rw [outside_value h]
  apply le_of_forall_lt;intro δ u
  have y : convert (Order.succ δ) ≤ b := ub ⟨_,l.succ_lt u,rfl⟩
  exact ((strict.id_le δ).trans_lt (strict (Order.lt_succ _))).trans_le y

theorem high (h : Chart T) (m : wt 5 T = Order.succ α) :
    ∃ p, T.n = p+1 ∧ T.Peak p (bare 4 1) 4 ∧ wt 5 (T.take p) = α ∧ Chart (T.take p) := by
  obtain ⟨i,t⟩ := h
  have v : 5 < T.n := by
    by_contra! e
    exact (zero_le.trans_lt (Order.lt_succ _)).ne (wt_empty e |>.symm.trans m)
  rcases (forest t).split v with ⟨p,w,q,_⟩|⟨a,h,p,q,w,o,_⟩
  · exact ⟨_,w,q,Order.succ_injective ((blocked w q (by decide) q.left).symm.trans m),⟨_,t.head (.take w q.left)⟩⟩
  have f : wt 5 T ≤ α := by
    rw [wt_limit q w o];apply Ordinal.iSup_le;intro n
    exact Order.lt_succ_iff.mp ((lt_wt (term_step q w o n)).trans_eq m)
  exact (f.not_gt ((Order.lt_succ α).trans_eq m.symm)).elim

theorem jump (l : Order.succ α < rho (left 0)) : convert α + ω ≤ convert (Order.succ α) := by
  obtain ⟨T,h,m⟩ := chart_range.mpr l
  obtain ⟨p,w,q,u,v⟩ := high h m
  rw [← m,h.value,← u,v.value,← Ordinal.iSup_natCast,(isNormal_add_right _).map_iSup bddAbove_of_small]
  have e (n : ℕ) : wt 4 (T.take p) + n ≤ wt 4 (term q n) := by
    induction n with
    | zero => rw [term_zero,Nat.cast_zero,add_zero]
    | succ n ih =>
      have h := wt_take (A:=term q (n+1)) (q.left.le.trans (border_ge p 4 n))
        (by rw [term_n];exact border_strict q.left (Nat.lt_succ_self n))
      rw [term_head] at h
      rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr (ih.trans_lt h)
  exact Ordinal.iSup_le fun n => (e n).trans (lt_wt (term_step q w le_rfl n)).le
end R5ZChainBill
