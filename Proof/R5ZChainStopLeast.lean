import R5ZChainStopRepeat

/-! 取同一原生后裔集中权最小的超界接缝。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
variable {T U V : Table} {r p a i : ℕ} {g : Addr} {κ : Ordinal.{0}}

structure Least (κ : Ordinal.{0}) (T : Table) : Prop where
  seam : Seam κ T
  over : κ < wt 4 T
  minimal : ∀ ⦃V⦄, Reach 4 V T → Seam κ V → κ < wt 4 V → wt 4 T ≤ wt 4 V

theorem minimize (b : Seam κ T) (h : κ < wt 4 T) : ∃ U, Reach 4 U T ∧ Least κ U := by
  let s : Set Ordinal.{0} := {x | ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U ∧ wt 4 U = x}
  obtain ⟨x,⟨U,k,f,v,rfl⟩,w⟩ := Ordinal.lt_wf.has_min s ⟨_,T,.refl,b,h,rfl⟩
  exact ⟨U,k,f,v,fun ⦃V⦄ e f' v' => le_of_not_gt (w _ ⟨V,e.trans k,f',v',rfl⟩)⟩

theorem Least.necessary (h : Least κ T) (o : Sources T) (v : Reach 4 V T) (k : κ < wt 4 V)
    (m : wt 4 V < wt 4 T) (l : 4 ≤ r) (f : Grove r V) : κ < wt 4 (V.take (r+1)) := by
  by_contra! paid
  obtain ⟨W,e,b,u⟩ := seek (via o v) ⟨l,f,.inl paid⟩ k
  exact (h.minimal (e.trans v) b u).not_gt ((monotone e le_rfl).trans_lt m)

theorem Least.where_cut (h : Least κ T) (o : Sources T) (b : Frame κ T r p) (q : T.Peak p g a)
    (u : r ≤ a) : a = r ∨ (r < a ∧ g = G ∧ ¬ T.Peak a (bare r 1) r) := by
  rcases u.eq_or_lt with e|e
  · exact .inl e.symm
  have k : ¬ T.Peak a (bare r 1) r := by
    intro v
    obtain ⟨_,l,f,y,t⟩ := b.reopen o q v h.over
    exact (h.minimal l f y).not_gt t
  exact .inr ⟨e,by_contra (fun m => k (b.arm o q e m)),k⟩

theorem Least.cross (h : Least κ T) (o : Sources T) (b : Frame κ T r p) (q : T.Peak p g r) :
    ∃ n, wt 4 (term q n) ≤ κ ∧
      κ < wt 4 ((term q (n+1)).take (border p r n+1)) := by
  obtain ⟨n,m,v⟩ := first q b.width b.left b.paid h.over
  have e := term_step q b.width b.left (n+1)
  have f := (shifted_body q b.left b.body (n+1)).1
  rw [next_root q.left] at f
  exact ⟨n,m,h.necessary o (.single e) v (lt_wt e) ((b.left.trans q.left.le).trans (border_ge _ _ _)) f⟩
end R5ZChainStop
