import R5ZChainBillCompare

/-! 一张失败票据在换算函数的同一开跳区间内。固定材料即固定弱母表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.PTO (rho)
open Ordinal
variable {T V : Table} {i j p n k : ℕ} {q : T.Peak p (bare 4 1) 4} {y t s : Cut}

theorem lot_lt (u : code s = lot j y 0) (v : code t = lot j y (n+1)) : R s < R t := by
  induction n generalizing t with
  | zero =>
    have a := v.trans (expose _ _ _ _)
    rw [next_col] at a
    obtain ⟨z,m,h⟩ := previous a
    rwa [R5PointAnchor.code_inj (m.trans (u.trans (expose _ _ _ _)).symm)] at h
  | succ n ih =>
    have a := v.trans (expose _ _ _ _)
    rw [next_col] at a
    obtain ⟨z,m,h⟩ := previous a
    exact (ih (m.trans (expose _ _ _ _).symm)).trans h

theorem coordinates (v : Failure i j q y n t) :
    convert (R y) = wt 4 (term q 0) ∧ wt 5 T = Order.succ (R y) ∧
    convert (Order.succ (R y)) = wt 4 T := by
  have c : Chart T := ⟨_,v.atRow⟩
  have k : wt 5 T = Order.succ (R y) := by rw [v.label,blocked v.last q (by decide) q.left]
  exact ⟨by rw [term_zero,v.label,(c.edge (.take v.last q.left)).value],k,by rw [← k,c.value]⟩

theorem ticket_gap (v : Failure i j q y n t) :
    convert (R y) < R t ∧ R t < wt 4 (term q (n+1)) ∧ wt 4 (term q (n+1)) < convert (Order.succ (R y)) := by
  obtain ⟨s,h,l⟩ := v.before 0 (Nat.zero_le _)
  rw [(coordinates v).1,(coordinates v).2.2]
  exact ⟨l.trans_lt (lot_lt h v.word),v.deficit,lt_wt (term_step q v.last le_rfl _)⟩

theorem not_chart {α β : Ordinal.{0}} (l : convert α < β) (r : β < convert (Order.succ α))
    (u : Chart V) : wt 4 V ≠ β := by
  rintro rfl
  rw [← u.value] at l r
  exact (strict.lt_iff_lt.mp r).not_ge (Order.succ_le_iff.mpr (strict.lt_iff_lt.mp l))

theorem same_parent {b k m j' : ℕ} {w : V.Peak b (bare 4 1) 4} {x : Cut}
    (u : Failure i j q y n t) (v : Failure k j' w x m s) : T = V ↔ R y = R x := by
  have leftRank := (coordinates u).2.1;have rightRank := (coordinates v).2.1
  constructor
  · rintro rfl;exact Order.succ_injective (leftRank.symm.trans rightRank)
  intro e
  obtain ⟨_,a,b⟩ := Chart.joint ⟨_,u.atRow⟩ ⟨_,v.atRow⟩
  exact unique a b (by rw [leftRank,rightRank,e])

theorem uniform_gap (h : Uniform) : ∃ α, convert α < R C ∧ R C < convert (Order.succ α) := by
  obtain ⟨i,T,p,q,y,n,j,_,h⟩ := h
  obtain ⟨_,_,w⟩ := h j le_rfl
  have low := (ticket_gap w).1.trans (w.budget.trans (R5PointAnchor.smaller Cap.active.ne _))
  have high : R C ≤ wt 4 (term q (n+1)) := by
    rw [R5PointAnchor.rank_limit Cap.active];apply Ordinal.iSup_le;intro m
    obtain ⟨_,_,u⟩ := h (m+j) (by omega)
    exact ((R5PointAnchor.increasing Cap.active).monotone (Nat.le_add_right m j)).trans
      ((lower (u.word.trans (expose _ _ _ _))).trans u.deficit.le)
  exact ⟨_,low,high.trans_lt (ticket_gap w).2.2⟩

theorem disjoint (h : Uniform) : ¬ Hit := by
  obtain ⟨_,l,r⟩ := uniform_gap h
  rintro ⟨_,v,e⟩;exact not_chart l r v e

theorem gap_iff : Uniform ↔ ∃ α, convert α < R C ∧ R C < convert (Order.succ α) := by
  refine ⟨uniform_gap,?_⟩
  rintro ⟨α,l,r⟩
  have k := Payment.successor ((show α ≤ convert α from strict.id_le α).trans_lt l)
  apply uniform
  · by_contra! e
    exact (strict k).not_ge ((outside_value e).trans_le r.le)
  rintro ⟨_,v,e⟩;exact not_chart l r v e
end R5ZChainBill
