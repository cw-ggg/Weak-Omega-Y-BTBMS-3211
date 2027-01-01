import R5ZChainStopInterval

/-! 固定母表及票据支号。若上端取等，剩余表严格从下方共尾；严格跨过时可固定一张表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
variable {T U : Table} {p n i j : ℕ} {q : T.Peak p (bare 4 1) 4}
  {y t : Cut} {α κ : Ordinal.{0}}

theorem proper (b : Failure i j q y n t) :
    ∃ U, Inside (R t) q n U ∧ wt 4 U < wt 4 (term q (n+1)) := by
  have l : 5 < p := by
    have m := (wt_pos (A:=Blocks.B 0 i) (d:=5) (by rw [Blocks.shape];omega)).trans_le b.fromRow
    by_contra! e
    rw [b.label,wt_empty (by rw [take_n];omega : (T.take p).n ≤ 5)] at m;exact lt_irrefl _ m
  have r := (path_four b.atRow).head (term_step q b.last le_rfl (n+1))
  have k := prior_paid b
  have s := next_origin q b.last le_rfl (of_forest ((forest b.atRow).step (.take b.last q.left))) k.le
  obtain ⟨V,v,z,m,f⟩ := seek_bound (sources r) s b.deficit
  obtain ⟨U,h,u⟩ := residual (v.trans r) z m
  have w := h.trans v
  obtain ⟨d,e⟩ := later q w (k.trans u.over)
  exact ⟨_,⟨w,u,k.le,d,e⟩,(monotone h le_rfl).trans_lt (f (by rw [term_n,border,border,Nat.succ_mul];omega))⟩

def Family (i j : ℕ) (q : T.Peak p (bare 4 1) 4) (y : Cut) (n : ℕ) :=
  ∀ m ≥ j, ∃ t, Failure i m q y n t

theorem Family.past (b : Family i j q y n) (l : α < R C) :
    ∃ m t, j ≤ m ∧ Failure i m q y n t ∧ α < R t := by
  obtain ⟨m,e⟩ := Cap.room l
  obtain ⟨t,h⟩ := b (m+j) (by omega)
  exact ⟨_,_,by omega,h,e.trans_le (((R5PointAnchor.increasing Cap.active).monotone (Nat.le_add_right m j)).trans
    (lower (h.word.trans (expose _ _ _ _))))⟩

theorem Family.window (b : Family i j q y n) :
    wt 4 (term q n) < R C ∧ R C ≤ wt 4 (term q (n+1)) := by
  obtain ⟨t,h⟩ := b j le_rfl
  refine ⟨(prior_paid h).trans (h.budget.trans (R5PointAnchor.smaller Cap.active.ne _)),?_⟩
  by_contra! v
  obtain ⟨_,_,_,f,k⟩ := b.past v
  exact k.asymm f.deficit

theorem Family.split (b : Family i j q y n) :
    (R C < wt 4 (term q (n+1)) ∧ ∃ U, Inside (R C) q n U ∧
      ∀ m t, Failure i m q y n t → R t < wt 4 U) ∨
    (R C = wt 4 (term q (n+1)) ∧ (∃ U, Inside (R C) q (n+1) U) ∧
      ∀ α < R C, ∃ m t V, j ≤ m ∧ Failure i m q y n t ∧ Inside (R t) q n V ∧
        α < R t ∧ R t < wt 4 V ∧ wt 4 V < R C) := by
  obtain ⟨_,f⟩ := b j le_rfl
  obtain ⟨l,h⟩ := b.window
  rcases h.eq_or_lt with e|e
  · refine .inr ⟨e,inside f.atRow f.last e.ge (e.trans_lt (term_inc q le_rfl _)),?_⟩
    intro α v
    obtain ⟨_,_,k,t,m⟩ := b.past v
    obtain ⟨_,u,w⟩ := proper t
    exact ⟨_,_,_,k,t,u,m,u.rest.over,w.trans_eq e.symm⟩
  obtain ⟨U,k⟩ := inside f.atRow f.last l.le e
  exact .inl ⟨e,U,k,fun _ _ z => z.budget.trans ((R5PointAnchor.smaller Cap.active.ne _).trans k.rest.over)⟩
end R5ZChainStop
