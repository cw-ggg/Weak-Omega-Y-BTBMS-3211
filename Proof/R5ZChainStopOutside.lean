import R5ZChainStopTrace

/-! 给定上游 Stop 的两种终态，保留其实际票据与同一支号的已付前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
variable {T W : Table} {p r a i j f n : ℕ} {g : Addr} {α : Ordinal.{0}}
  {s t x z : Cut} {c d : TBMS.Native.Column} {q : T.Peak p g a}

theorem on_stop (b : Surface i j T p c α z r q) (paid : wt 4 (term q n) ≤ R s)
    (u : Stop (activeRoot r a p n) (cutoff r a p n) W s d f x t)
    (v : Reach (cutoff r a p n) W (term q (n+1))) :
    ∃ U, Reach 4 U W ∧ Seam (R t) U ∧ R t < wt 4 U ∧
      border p a n < U.n ∧ U.take (border p a n) = term q n := by
  have l := b.left
  have k := b.root
  have e := q.left
  have w := border_ge p a n
  have y := paid.trans_lt u.slot.strict
  have m := weaken v (by unfold cutoff;omega : 4 ≤ cutoff r a p n)
  have o := sources (m.trans (b.path.head (term_step q b.book.bounds.2.2 (l.trans k) _)))
  have ori : Origin (R t) (W.take (activeRoot r a p n+1)) := by
    rcases k.eq_or_lt with h|h
    · obtain ⟨g',_⟩ := b.restart h 0
      subst a g
      simp only [cutoff,activeRoot,↓reduceIte] at v ⊢
      rw [stable v];exact .inr (.inr ⟨_,_,_,q,n,l,sources b.path,b.book.bounds.2.2,b.body,y.le,rfl⟩)
    simp only [cutoff,activeRoot,if_neg h.ne,add_zero] at v ⊢
    refine .inl ?_
    rw [← take_take W (by omega : r+1 ≤ border p a n),stable v,term_head]
    exact (monotone (R5ZChainContinue.truncate (by omega) (by rw [term_n];omega)) le_rfl).trans y.le
  obtain ⟨U,e',s',k'⟩ := from_stop u o (by unfold activeRoot;split <;> omega) ori
  exact ⟨_,e',s',k',later q (e'.trans m) (y.trans k')⟩

theorem outside (b : Surface i j T p c α z r q) (l : 0 < j) (over : R z < wt 4 T) :
    ∃ n W d x t U, Stop (activeRoot r a p n) (cutoff r a p n) W (child z (n+1)) d
        (j+1+(n+1)) x t ∧ Reach (cutoff r a p n) W (term q (n+1)) ∧
      Reach 4 U W ∧ Seam (R t) U ∧ border p a n < U.n ∧ U.take (border p a n) = term q n ∧
      wt 4 (term q n) ≤ R (child z (n+1)) ∧ R (child z (n+1)) < R t ∧
      R t ≤ R (child z (n+2)) ∧ R t < wt 4 U ∧ wt 4 U ≤ wt 4 W := by
  obtain ⟨n,W,d,x,t,h,u,v,w⟩ := b.outside l over
  obtain ⟨U,f,k,m,y,e⟩ := on_stop b (h n le_rfl) u v
  exact ⟨_,_,_,_,_,_,u,v,f,k,y,e,h n le_rfl,u.slot.strict,w,m,monotone f le_rfl⟩
end R5ZChainStop
