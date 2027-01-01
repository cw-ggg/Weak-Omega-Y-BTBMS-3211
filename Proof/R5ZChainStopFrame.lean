import R5ZChainStopCarry

/-! 清空后的末列与刚刚搬运的标记有完全相同的地址集合。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
variable {T U : Table} {r p n s i : ℕ} {g : Addr} {κ : Ordinal.{0}}

theorem marker (q : T.Peak p (bare r 0) r) (o : Sources T) (w : T.n = p+1)
    (f : Grove r (T.take p)) (l : 4 ≤ r) (n : ℕ) :
    term q n g g.q (rootAt r p n) ↔ T g g.q r := by
  cases n with
  | zero => rw [rootAt,zero_mul,add_zero];exact term_pre q 0 q.left
  | succ n =>
    rw [next_root q.left]
    exact ⟨fun h => back o w f l h,fun h => Table.root (forward q n h)⟩

structure Frame (κ : Ordinal.{0}) (U : Table) (r p : ℕ) : Prop where
  left : 4 ≤ r
  right : r < p
  width : U.n = p+1
  body : Grove r (U.take p)
  paid : wt 4 (U.take p) ≤ κ
  equal : ∀ {g : Addr}, U g g.q p ↔ U g g.q r
  full : ∀ {g : Addr}, U g g.q r → U g r p
  low : ∀ {s : ℕ}, 4 ≤ s → ¬ U (bare s 1) s r

theorem framed (h : Seam κ U) : ∃ r p, Frame κ U r p := by
  obtain ⟨T,r,p,q,n,l,o,w,f,t,rfl⟩ := h
  have k : rootAt r p n < border p r n := Nat.add_lt_add_right q.left _
  have b : border p r n+1 ≤ (term q (n+1)).n := by rw [term_n];exact border_strict q.left (Nat.lt_succ_self n)
  have e : ((term q (n+1)).take (border p r n+1)).take (border p r n) = term q n := by
    rw [take_take _ (Nat.le_succ _),term_head]
  have m {g : Addr} : (term q (n+1)).take (border p r n+1) g g.q (rootAt r p n) ↔ T g g.q r := by
    rw [← marker q o w f l n,← e];exact (take_same _ _ k).symm
  refine ⟨_,_,l.trans (Nat.le_add_right _ _),k,by rw [take_n,min_eq_left b],
    by rw [e];exact (shifted_body q l f n).1,by rwa [e],?_,?_,?_⟩
  · intro g;rw [m,take_bit,and_iff_right (Nat.lt_succ_self _)]
    exact ⟨fun v => back o w f l v,fun v => Table.root (forward q n v)⟩
  · intro g h;exact take_bit.mpr ⟨Nat.lt_succ_self _,forward q n (m.mp h)⟩
  intro s y h
  have x := (m (g:=bare s 1)).mp h
  exact (Addr.tip_left .sky (Table.lt x) 1 0).not_ge (o.cap y x q.bit)
end R5ZChainStop
