import R5ZChainBillPeak

/-! 冻结已经支付的各份。一个记录只保存至新标记为止的前缀。
每次开新份，旧标记后体的实际权就是冻结头的材料秩。 -/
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

abbrev startCol (j : ℕ) := Cap.pair (j+1) (j-1)
abbrev cap (j : ℕ) := R (child C (j+1))

inductive Book (i j : ℕ) : Table → ℕ → Column → Ordinal.{0} → Prop
  | start : Book i j ((Blocks.B 0 (i+1)).take 5) 4 (startCol j) (rho (row 0 i))
  | push {V : Table} {p r : ℕ} {c : Column} {α : Ordinal.{0}} {x t : Cut}
      (q : V.Peak p (bare r 1) r) (prior : Book i j (V.take (r+1)) r c α)
      (body : Grove r (V.take p)) (tag : R x = wt (r+1) (V.take p)) (small : R x ≤ α)
      (word : code t = rowCode j c x) (paid : wt 4 (V.take p) ≤ R t) :
      Book i j q.down p (put j c x) (R x)

theorem Book.bounds (b : Book i j T r c α) : 4 ≤ r ∧ α ≤ rho (row 0 i) ∧ T.n = r+1 := by
  induction b with
  | start => exact ⟨le_rfl,le_rfl,by rw [take_n,Blocks.shape];omega⟩
  | push q _ _ _ h _ _ ih => exact ⟨ih.1.trans q.left.le,h.trans ih.2.1,q.down_n⟩

theorem Book.base (b : Book i j T 4 c α) (h : rho (row 0 i) < R (child C j)) :
    wt 4 T < R (child C j) := by
  cases b with
  | start =>
    have y := stable (last_row i)
    rw [← y]
    have l := wt_take (A:=Blocks.B 0 i) (by decide : 4 ≤ 5) (by rw [Blocks.shape];omega)
    exact (l.trans_eq (Segment.cut 0 i).2.1).trans h
  | push q m => exact (q.left.not_ge m.bounds.1).elim

structure Active (i j : ℕ) (T : Table) (r : ℕ) (c : Column) (α : Ordinal.{0}) (x z : Cut) : Prop where
  head : Book i j (T.take (r+1)) r c α
  grove : Grove r T
  label : R x = wt (r+1) T
  within : R x ≤ α
  word : code z = rowCode j c x
  small : R z < cap j
  path : Reach 4 T (Blocks.B 0 (i+1))

theorem Active.inner (b : Active i j T r c α x z) (e : Edge (r+1) U T) (f : Grove r U) :
    ∃ y t, Active i j U r c α y t ∧ R t < R z := by
  obtain ⟨y,l⟩ := Height.obtain_rank ((lt_wt e).trans_eq b.label.symm)
  have k := l.trans_lt ((lt_wt e).trans_eq b.label.symm)
  obtain ⟨t,g,d⟩ := replace b.word k 0
  have u := b.head.bounds.1
  refine ⟨y,t,⟨by rw [stable (.single e)];exact b.head,f,l,k.le.trans b.within,g,d.trans b.small,
    b.path.head ?_⟩,d⟩
  cases e with
  | take w v => exact .take w (by omega)
  | copy w q v t m => exact .copy w q (by omega) t m

theorem append (q : T.Peak p (bare r 1) r) (w : T.n = p+1)
    (b : Active i j (term q n) (rootAt r p n) (priorCol j c y n) β y t)
    (ok : wt 4 (term q n) ≤ R t) :
    Book i j ((term q (n+1)).take (rootAt r p (n+1)+1)) (rootAt r p (n+1))
      (priorCol j c y (n+1)) (R y) := by
  obtain ⟨V,m,g,k⟩ := seam q w n
  rw [next_root q.left,next_col,← k]
  apply Book.push (t:=t) (α:=β) m
  · have a := b.head
    rw [← g,take_take _ m.left] at a;exact a
  · rw [g];exact b.grove
  · rw [g];exact b.label
  · exact b.within
  · exact b.word
  rw [g];exact ok
end
end R5ZChainBill
