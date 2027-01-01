import R5ZChainBillFactor

/-! 每份的实际材料。早切从新标记后一列读，晚切从新臂根本身读。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5TriProbe (R)
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open Ordinal
open scoped Ordinal
variable {T : Table} {r a p j i n : ℕ} {g : Addr} {q : T.Peak p g a}
  {c : TBMS.Native.Column} {z : Cut} {α : Ordinal.{0}}

theorem Surface.delta (b : Surface i j T p c α z r q) (u : r < a) :
    wt a (T.take p) = α - wt (r+1) (T.take a) := by
  have v := factor b.body (by have := b.left;omega) u
    (fun _ => (b.control u).transport ((take_same _ _).symm q.left))
  rw [b.amount,take_take _ q.left.le] at v
  rw [v,Ordinal.add_sub_cancel]

theorem Surface.unit (b : Surface i j T p c α z r q) (u : r < a) (n : ℕ) :
    wt (border p a n) (term q (n+1)) = wt a (T.take p) := by
  have l := b.left
  obtain ⟨δ,_,_,e,m⟩ := b.back u
  have h := renewed q u (b.control u) b.low.2.le (n+1)
  rw [next_root q.left] at h
  have k := factor (m (n+1)).1 (by omega) h.left (fun _ => h)
  rw [term_head,(m (n+1)).2,(m n).2,Nat.cast_succ,mul_add,mul_one,← add_assoc] at k
  rw [b.delta u,e,Ordinal.add_sub_cancel]
  exact (isNormal_add_right _).strictMono.injective k.symm

abbrev cutoff (r a p n : ℕ) := border p a n + if r = a then 1 else 0

theorem Surface.local_cost (b : Surface i j T p c α z r q) (n : ℕ) :
    wt (cutoff r a p n) (term q (n+1)) = wt (max (r+1) a) (T.take p) ∧
    wt (max (r+1) a) (T.take p) ≤ α := by
  rcases b.root.eq_or_lt with h|u
  · subst a
    obtain ⟨_,_,e⟩ := b.restart rfl (n+1)
    rw [next_root q.left] at e
    rw [cutoff,if_pos rfl,max_eq_left (Nat.le_succ _),b.amount];exact ⟨e,le_rfl⟩
  obtain ⟨_,_,h,e,_⟩ := b.back u
  rw [cutoff,if_neg u.ne,add_zero,max_eq_right u,b.unit u,b.delta u]
  refine ⟨rfl,?_⟩
  nth_rw 1 [e];rw [Ordinal.add_sub_cancel];exact h

theorem Surface.empty (b : Surface i j T p c α z r q) (e : α = 0) :
    a = r ∧ p = r+1 ∧ g = bare r 0 := by
  have k : p ≤ r+1 := by
    by_contra! u
    have h := wt_pos (A:=T.take p) (by rw [take_n];have := q.bound;omega : r+1 < (T.take p).n)
    exact h.ne (b.amount.trans e).symm
  have u := b.root;have o := q.left
  exact ⟨by omega,by omega,(b.restart (by omega) 0).1⟩
end R5ZChainBill
