import R5ZChainBillBook

/-! 对所有先前已经支付的份，末列一头始终可以再拆。
较后份的已付证明来自同一个母表的较早孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open TBMS.Native (Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {T U V : Table} {r p j n i : ℕ} {x y z t : Cut} {c : Column} {α β : Ordinal.{0}}

theorem Active.roll (b : Active i j T r c α x z) (w : T.n = p+1) (q : T.Peak p (bare r 1) r)
    (f : Grove r (T.take p))
    (earlier : ∀ m < n, ∀ y t β,
      Active i j (term q m) (rootAt r p m) (priorCol j c y m) β y t → R t < R z → wt 4 (term q m) ≤ R t) :
    ∃ y t β, Active i j (term q n) (rootAt r p n) (priorCol j c y n) β y t ∧
      R t < R z ∧ Order.succ (R y) = R x := by
  have l := b.head.bounds.1
  obtain ⟨y,u⟩ := Height.obtain_rank ((lt_wt (Edge.take w q.left)).trans_eq b.label.symm)
  have d : Order.succ (R y) = R x := by rw [u,b.label,blocked w q (Nat.lt_succ_self r) q.left]
  have a : R y < R x := (Order.lt_succ _).trans_eq d
  suffices h : ∃ t β, Active i j (term q n) (rootAt r p n) (priorCol j c y n) β y t ∧ R t < R z by
    obtain ⟨t,β,h,v⟩ := h;exact ⟨y,t,β,h,v,d⟩
  induction n with
  | zero =>
    obtain ⟨t,g,v⟩ := replace b.word a 0
    refine ⟨t,α,?_,v⟩
    rw [term_zero,rootAt,zero_mul,add_zero]
    exact ⟨by rw [take_take _ q.left];exact b.head,f,u,a.le.trans b.within,g,v.trans b.small,
      b.path.head (.take w (l.trans q.left.le))⟩
  | succ n ih =>
    obtain ⟨t,β,h,v⟩ := ih (fun m k => earlier m (Nat.lt_succ_of_lt k))
    have h' := append q w h (earlier n (Nat.lt_succ_self n) y t β h v)
    obtain ⟨t',g,v'⟩ := replace b.word a (n+1)
    obtain ⟨f',e⟩ := copies q f (by omega) (n+1)
    exact ⟨t',R y,⟨h',f',u.trans e.symm,le_rfl,g,v'.trans b.small,
      b.path.head (term_step q w l _)⟩,v'⟩

abbrev Solvent (i j : ℕ) (δ : Ordinal.{0}) (T : Table) :=
  ∀ ⦃r c α x z⦄, Active i j T r c α x z → R z ≤ δ → wt 4 T ≤ R z

theorem simplify {δ : Ordinal.{0}} (b : Active i j T r c α x z) (l : r+1 < T.n)
    (k : R z ≤ δ) (ih : ∀ U, Edge 4 U T → Solvent i j δ U) : wt 4 T ≤ R z := by
  have m := b.head.bounds.1
  rcases b.grove.split l with ⟨p,w,q,f⟩|⟨x,h,a,q,w,v,f⟩
  · rw [wt_limit q w m];apply Ordinal.iSup_le;intro n
    obtain ⟨_,_,_,b',u,_⟩ := b.roll (n:=n) w q f (fun _ _ _ _ _ e d => ih _ (term_step q w m _) e (d.le.trans k))
    exact (ih _ (term_step q w m n) b' (u.le.trans k)).trans u.le
  have r' : 4 ≤ a := by omega
  rw [wt_limit q w r'];apply Ordinal.iSup_le;intro n
  obtain ⟨_,_,b',u⟩ := b.inner (term_step q w v n) (f n)
  exact (ih _ (term_step q w r' n) b' (u.le.trans k)).trans u.le
end
end R5ZChainBill
