import R5ZChainBillCross

/-! 一个弱点、一个材料、同一支号对所有足够大的真实普通预算同时超价。 -/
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
variable {T : Table} {i j p n : ℕ} {q : T.Peak p (bare 4 1) 4} {y t : Cut}

theorem one_index (w : T.n = p+1) (low : wt 4 (term q 0) < R C) (high : R C < wt 4 T) :
    ∃ n, wt 4 (term q n) < R C ∧ R C ≤ wt 4 (term q (n+1)) := by
  classical
  rw [wt_limit q w le_rfl,Ordinal.lt_iSup_iff] at high
  obtain ⟨k,h⟩ := high
  have e : ∃ m, R C ≤ wt 4 (term q m) := ⟨_,h.le⟩
  have f : Nat.find e ≠ 0 := by
    intro u;have v := Nat.find_spec e;rw [u] at v;exact low.not_ge v
  obtain ⟨n,u⟩ := Nat.exists_eq_succ_of_ne_zero f
  exact ⟨_,lt_of_not_ge (Nat.find_min e (by omega : n < Nat.find e)),by have z := Nat.find_spec e;rw [u] at z;exact z⟩

theorem uniform_step (u : place i T) (w : T.n = p+1) (l : 2 ≤ j)
    (b : rho (row 0 i) < R (child C j)) (a : R y = wt 5 (T.take p))
    (low : wt 4 (term q n) < R (child C j)) (bad : R C ≤ wt 4 (term q (n+1))) :
    ∃ t, Failure i j q y n t := by
  have e : Edge 5 (T.take p) T := .take w q.left
  have m := (lt_wt e).trans_le ((monotone u le_rfl).trans_eq (lower_exact i))
  have f := (forest u).step e
  have v : wt 5 (Blocks.B 0 i) ≤ R y := by
    rw [a]
    by_contra! h
    have z : wt 5 T ≤ wt 5 (Blocks.B 0 i) := by rw [blocked w q (by decide) q.left];exact Order.succ_le_iff.mpr h
    exact (bad.trans_lt (lt_wt (term_step q w le_rfl _))).not_ge
      ((old u z).trans (b.trans (R5PointAnchor.smaller Cap.active.ne _)).le)
  have write (k : ℕ) : ∃ s, code s = lot j y k ∧ R s < cap j :=
    Cap.initialized (g:=j-1) (by omega) (by omega) (a.trans_lt (m.trans b)) k
  obtain ⟨t,r,pay⟩ := write (n+1)
  refine ⟨_,u,w,f,v,a.trans_lt m,a,fun _ k => (each q f k).trans a.symm,?_,r,pay,
    (pay.trans (R5PointAnchor.smaller Cap.active.ne _)).trans_le bad⟩
  intro k z
  obtain ⟨s,d,_⟩ := write k
  exact ⟨_,d,(monotone (earlier q le_rfl z) le_rfl).trans (low.le.trans
    (lower (d.trans (expose _ _ _ _))))⟩

def Uniform := ∃ i T p, ∃ q : Table.Peak T p (bare 4 1) 4, ∃ y n j,
    2 ≤ j ∧ ∀ m ≥ j, Payment.Reserve 0 i m ∧ ∃ t, Failure i m q y n t

theorem uniform (b : R C < rho (left 0)) (no : ¬ Hit) : Uniform := by
  obtain ⟨i,T,p,q,u,w,h,v,k⟩ := high_cross b no
  obtain ⟨n,l,g⟩ := one_index w v k
  obtain ⟨j,d⟩ := Cap.room (max_lt h l)
  have a := (lt_wt (Edge.take w q.left)).trans_le ((monotone u le_rfl).trans_eq (lower_exact _))
  obtain ⟨y,f⟩ := Height.obtain_rank (a.trans h)
  refine ⟨i,_,_,q,y,n,j+2,by omega,?_⟩
  intro m r
  obtain ⟨e,s⟩ := max_lt_iff.mp (d.trans_le ((R5PointAnchor.increasing Cap.active).monotone (by omega : j ≤ m)))
  exact ⟨reserve e (by omega),uniform_step u w (by omega) e f s g⟩

theorem dichotomy : R C < rho (left 0) ↔ Hit ∨ Uniform := by
  constructor
  · intro h;by_cases v : Hit
    · exact .inl v
    exact .inr (uniform h v)
  rintro (⟨_,v,r⟩|⟨i,T,p,q,y,n,j,_,h⟩)
  · exact r.symm.trans_lt v.below.1
  have u : R C ≤ wt 4 (term q (n+1)) := by
    rw [R5PointAnchor.rank_limit Cap.active];apply Ordinal.iSup_le;intro m
    obtain ⟨_,_,w⟩ := h (m+j) (by omega)
    exact ((R5PointAnchor.increasing Cap.active).monotone (Nat.le_add_right m j)).trans
      ((lower (w.word.trans (expose _ _ _ _))).trans w.deficit.le)
  obtain ⟨_,_,w⟩ := h j le_rfl
  exact u.trans_lt ((lt_wt (term_step q w.last le_rfl _)).trans (Chart.below ⟨_,w.atRow⟩).1)
end R5ZChainBill
