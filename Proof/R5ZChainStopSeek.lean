import R5ZChainStopMark

/-! 始终保留同一个严格超价。内步和高切均不能成为归纳终点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T V U : Table} {r a p n i : ℕ} {g : Addr} {κ : Ordinal.{0}}

theorem seek_bound (o : Sources T) (b : Stage κ T r) (h : κ < wt 4 T) :
    ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U ∧ (r+1 < T.n → wt 4 U < wt 4 T) := by
  induction T using (R5Series.wf 4).induction generalizing r with
  | h T ih =>
    have l := b.left
    have go {V s} (e : Edge 4 V T) (f : Stage κ V s) (z : κ < wt 4 V) :
        ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U ∧ (r+1 < T.n → wt 4 U < wt 4 T) := by
      obtain ⟨U,v,t,k,_⟩ := ih _ e (via o (.single e)) f z
      exact ⟨U,v.tail e,t,k,fun _ => (monotone v le_rfl).trans_lt (lt_wt e)⟩
    rcases b.body.width.eq_or_lt with w|w
    · have v := b.origin
      rw [take_long w.ge] at v
      rcases v with y|⟨s,p,g,a,q,u⟩|y
      · exact (h.not_ge y).elim
      · have k := u.left.trans u.root
        obtain ⟨n,y,t⟩ := first q u.width k u.paid h
        obtain ⟨s,f⟩ := u.step o y
        exact go (term_step q u.width k _) f t
      exact ⟨_,.refl,y,h,by omega⟩
    rcases b.body.split w with ⟨p,e,q,f⟩|⟨p,g,a,q,e,y,f⟩
    · rcases le_or_gt (wt 4 (T.take p)) κ with u|u
      · obtain ⟨n,d,m⟩ := first q e l u h
        exact go (term_step q e l _) (next_origin q e l f d) m
      exact go (.take e (l.trans q.left.le)) (b.inner (.take e q.left) f) u
    have m : 4 ≤ a := by omega
    rw [wt_limit q e m,Ordinal.lt_iSup_iff] at h
    obtain ⟨n,k⟩ := h
    exact go (term_step q e m _) (b.inner (term_step q e y _) (f n)) k

theorem seek (o : Sources T) (b : Stage κ T r) (h : κ < wt 4 T) :
    ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U := by
  obtain ⟨U,u,b',t,_⟩ := seek_bound o b h
  exact ⟨_,u,b',t⟩

theorem start (f : Grove 4 T) (h : 1 ≤ κ) : Stage κ T 4 := by
  have k : (T.take 5).n = 4+1 := by rw [take_n];exact min_eq_left f.width
  refine ⟨le_rfl,f,Or.inl ?_⟩
  rw [wt_blank k le_rfl (fun {_ _} v u => v.not_gt (Table.lt u)),wt_empty (by rw [take_n];omega),
    Order.succ_eq_add_one,zero_add];exact h

theorem chart (v : Chart T) (b : 1 ≤ κ) (h : κ < wt 4 T) :
    ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U := by
  obtain ⟨i,t⟩ := v
  exact seek (sources (path_four t)) (start (of_forest (forest t)) b) h

theorem exact_test (l : 1 ≤ κ) : κ < rho (left 0) ↔
    ∃ i U, Reach 4 U (Blocks.B 0 (i+1)) ∧ Seam κ U ∧ κ < wt 4 U := by
  constructor
  · intro h
    obtain ⟨T,c,e⟩ := chart_range.mpr h
    obtain ⟨U,u,b,k⟩ := chart c l (e.symm.trans_lt c.grows)
    obtain ⟨i,t⟩ := c
    exact ⟨_,_,u.trans (path_four t),b,k⟩
  rintro ⟨i,U,v,_,h⟩
  exact h.trans ((monotone v le_rfl).trans_lt (Chart.below ⟨_,.refl⟩).1)

theorem dichotomy_seam : Hit ∨ Uniform ↔
    ∃ i U, Reach 4 U (Blocks.B 0 (i+1)) ∧ Seam (R C) U ∧ R C < wt 4 U := by
  rw [← dichotomy,exact_test knownC.1.le]
end R5ZChainStop
