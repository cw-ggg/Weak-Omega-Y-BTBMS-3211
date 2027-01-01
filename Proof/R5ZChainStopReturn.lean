import R5ZChainStopEscape

/-! 已给出的 Stop 也可直接压到 Rest。原支号和票据均不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T W : Table} {p r a i j f n : ℕ} {g : Addr} {α : Ordinal.{0}}
  {s t x z : Cut} {c d : TBMS.Native.Column} {q : T.Peak p g a}

theorem returned (b : Surface i j T p c α z r q) (paid : wt 4 (term q n) ≤ R s)
    (u : Stop (activeRoot r a p n) (cutoff r a p n) W s d f x t)
    (v : Reach (cutoff r a p n) W (term q (n+1))) :
    ∃ U, Reach 4 U W ∧ Rest (R t) U ∧ R s < R t ∧ R t < wt 4 U ∧ wt 4 U ≤ wt 4 W ∧
      border p a n < U.n ∧ U.take (border p a n) = term q n := by
  obtain ⟨V,m,k,e,_⟩ := on_stop b paid u v
  have l := b.left
  have y := b.root
  have h := q.left
  have z := border_ge p a n
  have w := weaken v (by unfold cutoff;omega : 4 ≤ cutoff r a p n)
  obtain ⟨U,t',f'⟩ := residual (m.trans (w.trans (b.path.head (term_step q b.book.bounds.2.2 (l.trans y) _)))) k e
  have p' := t'.trans m
  exact ⟨U,p',f',u.slot.strict,f'.over,monotone p' le_rfl,
    later q (p'.trans w) ((paid.trans_lt u.slot.strict).trans f'.over)⟩

theorem hit_cofinal (h : Hit) : ∃ i J, ∀ j ≥ J,
    ∃ T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ y n t V,
      Failure i j q y n t ∧ Inside (R t) q n V ∧ R (child C j) ≤ R t ∧ R t < wt 4 V ∧
      wt 4 V < wt 4 (term q (n+1)) ∧ wt 4 (term q (n+1)) < R C ∧ ¬ Chart V := by
  obtain ⟨i,J,u⟩ := hit_tail.mp h
  refine ⟨i,J,fun j e => ?_⟩
  obtain ⟨T,p,q,y,n,t,b,k⟩ := u j e
  obtain ⟨V,d,m⟩ := proper b
  obtain ⟨l,_,a⟩ := ticket_gap b
  exact ⟨_,_,_,_,_,_,_,b,d,floor b,d.rest.over,m,(lt_wt (term_step q b.last le_rfl _)).trans_le k,
    fun c => not_chart (l.trans d.rest.over) (m.trans a) c rfl⟩

theorem equal_C : rho (left 0) = R C ↔ (∀ i, ∃ J, ∀ j ≥ J, ¬ Break i j) ∧
    ∀ j, ∃ i, R (child C j) < rho (row 0 i) := by
  rw [← rows,le_antisymm_iff]
  refine and_congr_right fun _ => ⟨fun h j => ?_,fun h => ?_⟩
  · have k := (R5PointAnchor.smaller Cap.active.ne j).trans_le h
    rw [left,← Blocks.cofinal _ _ (by decide),Ordinal.lt_iSup_iff] at k
    exact k
  rw [R5PointAnchor.rank_limit Cap.active]
  apply Ordinal.iSup_le;intro j
  obtain ⟨i,k⟩ := h j
  exact (k.trans (R5ZChainBill.row_lt i)).le
end R5ZChainStop
