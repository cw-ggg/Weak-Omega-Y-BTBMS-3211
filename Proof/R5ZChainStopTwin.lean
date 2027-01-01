import R5ZChainStopLeast

/-! 切在标记时，第二次清空把最高地址和控制根同时恢复到旧标记的值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open OneY.Normalization (push)
open Ordinal
variable {T U : Table} {r p n a i : ℕ} {g : Addr} {κ : Ordinal.{0}}

-- 将上游 renewed 的旧峰放宽到任意地址及任意更早的父列。
theorem echo (q : T.Peak p g r) (v : T.Peak r g i) (n : ℕ) :
    (term q n).Peak (rootAt r p n) g i := by
  cases n with
  | zero =>
    rw [rootAt,zero_mul,add_zero];exact v.transport (term_pre _ _ q.left).symm
  | succ n =>
    rw [next_root q.left]
    have m := (R5Series.tiles q (n+1)).block n (Nat.le_succ _)
    have w : border p r n < border p r (n+1) := border_strict q.left (Nat.lt_succ_self n)
    have old {u j} (e : j < r) : term q (n+1) u j (border p r n) ↔ T u j r := by
      rw [term,take_bit,and_iff_right w,m.late (Nat.lt_succ_self p) q.left.le e,q.left_iff e]
    refine ⟨(old v.left).mpr v.bit,?_⟩
    intro u j b
    rcases lt_or_ge j r with e|e
    · exact v.high ((old e).mp b)
    have z := (take_bit.mp b).2
    rw [border,← push_right q.left.le] at z
    obtain ⟨k,b',y⟩ := Span.push_range q.left (Table.lt z)
    have c : r ≤ k := le_of_not_gt fun f => (e.trans y.cap).not_gt ((push_left f).trans_lt f)
    obtain ⟨_,_,d,u'⟩ := m.back (Nat.lt_succ_self p) b' y z
    have f := shiftMono r (n*(p-r)) ((q.right_iff c).mp d).2
    rw [map_left (valid v.bit) ((Table.size v.bit).trans v.left)] at f
    exact ⟨u'.trans f.le,fun eq => ((u'.trans_lt f).ne eq).elim⟩

structure Twin (κ : Ordinal.{0}) (T : Table) (r p : ℕ) (g : Addr) (i : ℕ) : Prop where
  left : 4 ≤ r
  right : r < p
  width : T.n = p+1
  origin : T.Peak r g i
  last : T.Peak p g i
  grove : Grove r (T.take p)
  paid : wt 4 (T.take p) ≤ κ
  over : κ < wt 4 T

theorem twin (h : Least κ T) (o : Sources T) (b : Frame κ T r p) (q : T.Peak p g r)
    (v : T.Peak r g i) :
    ∃ V s x, Reach 4 V T ∧ wt 4 V < wt 4 T ∧ Twin κ V s x g i := by
  obtain ⟨n,m,k⟩ := h.cross o b q
  have l : rootAt r p n < border p r n := Nat.add_lt_add_right q.left _
  have u : border p r n+1 ≤ (term q (n+1)).n := by rw [term_n];exact border_strict q.left (Nat.lt_succ_self n)
  have z := b.left.trans (Nat.le_add_right r (n*(p-r)))
  have e := R5ZChainContinue.truncate (z.trans (l.trans (Nat.lt_succ_self _)).le) u
  have w := term_step q b.width b.left (n+1)
  have it := echo q v (n+1)
  rw [next_root q.left] at it
  have y : ((term q (n+1)).take (border p r n+1)).take (border p r n) = term q n := by
    rw [take_take _ (Nat.le_succ _),term_head]
  refine ⟨_,_,_,e.tail w,(monotone e le_rfl).trans_lt (lt_wt w),z,l,by rw [take_n,min_eq_left u],?_,
    it.transport ((take_same _ _).symm (Nat.lt_succ_self _)),by rw [y];exact (shifted_body q b.left b.body n).1,
    by rwa [y],k⟩
  have t := echo q v n;rw [← y] at t
  exact t.transport (take_same _ _ l)
end R5ZChainStop
