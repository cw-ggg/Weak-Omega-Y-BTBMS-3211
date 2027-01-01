import R5ZChainBillSuffix

/-! 控制晚于原标记时，所有正份重返同标记的森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OneY.Normalization (push)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
noncomputable section
variable {T : Table} {r a p j i n : ℕ} {g : Addr} {q : T.Peak p g a}
  {c : TBMS.Native.Column} {z : Cut} {α : Ordinal.{0}}

theorem slide (q : T.Peak p g a) (n : ℕ) : (T.take p).Slide (term q n) a (n*(p-a)) (T.take p).n := by
  rw [take_n,min_eq_left q.bound.le]
  apply (((((R5Series.tiles q n).block n le_rfl).restrict (Nat.le_succ _)).source
    ((take_same T p).trans q.down_same.symm))).target (take_same _ _).symm
  intro j h;unfold push border;split <;> omega

theorem Surface.back (b : Surface i j T p c α z r q) (u : r < a) :
    ∃ δ, 0 < δ ∧ δ ≤ α ∧ α = wt (r+1) (T.take a) + δ ∧
      ∀ n : ℕ, Grove r (term q n) ∧ wt (r+1) (term q n) = α + δ*n := by
  have o := b.control u
  have l := b.left
  have e := q.left
  have w := q.bound
  obtain ⟨δ,h,m⟩ := suffix b.body (by omega) u (by rw [take_n];omega)
    (fun _ => o.transport ((take_same _ _).symm e))
  rw [b.amount,take_take _ e.le] at h
  have y : 0 < δ := by
    by_contra! v
    have k := wt_take (A:=T.take p) u (by rw [take_n];omega : a < (T.take p).n)
    rw [take_take _ e.le,b.amount,h,le_antisymm v zero_le,add_zero] at k
    exact (lt_irrefl _ k).elim
  refine ⟨δ,y,le_add_self.trans_eq h.symm,h,?_⟩
  intro n;induction n with
  | zero => rw [term_zero,Nat.cast_zero,mul_zero,add_zero];exact ⟨b.body,b.amount⟩
  | succ n ih =>
    have k : a+(n+1)*(p-a) = border p a n := next_root e n
    obtain ⟨f,d⟩ := m (slide q (n+1)) (by rw [term_n,take_n,border];omega)
      (fun _ => renewed q u o b.low.2.le (n+1)) (by rw [k,term_head];exact ih.1)
    rw [k,term_head,ih.2,add_assoc] at d
    exact ⟨f,by rw [d,Nat.cast_succ,mul_add,mul_one]⟩

theorem Surface.weight (b : Surface i j T p c α z r q) (u : r < a) :
    wt (r+1) T = α + (α - wt (r+1) (T.take a))*ω := by
  obtain ⟨δ,h,_,e,m⟩ := b.back u
  have d : α - wt (r+1) (T.take a) = δ := by rw [e,Ordinal.add_sub_cancel]
  rw [d,wt_limit q b.book.bounds.2.2 u]
  simp_rw [fun n => (m n).2]
  conv => rhs;rhs;rhs;rw [← Ordinal.iSup_natCast]
  rw [(isNormal_mul_right h).map_iSup bddAbove_of_small,(isNormal_add_right _).map_iSup bddAbove_of_small]

theorem Surface.restart (b : Surface i j T p c α z r q) (e : r = a) (n : ℕ) :
    g = bare r 0 ∧ Grove (rootAt r p n) (term q n) ∧ wt (rootAt r p n+1) (term q n) = α := by
  subst a
  have l := b.left
  obtain ⟨f,u⟩ := b.body.shift (by omega) (slide q n) (by rw [term_n,take_n,border];have := q.bound;omega)
  refine ⟨?_,f,u.trans b.amount⟩
  exact b.kind.resolve_right (by rintro ⟨_,u,v,_⟩;omega)
end
end R5ZChainBill
