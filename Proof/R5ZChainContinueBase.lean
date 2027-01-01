import R5ZChainContinueReserve

/-! 正支、空宿主和第一高切仍只在旧前缀上读到前六列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal
variable {T V : Table} {i a x k d j : ℕ} {s : List ℕ}

noncomputable abbrev source := R5Series.board (R5ZChain.branch 0 0)

theorem original : Blocks.B 0 0 = source := by
  rw [← Blocks.board_eq,← row,Zero.row_zero]

theorem stable (e : Reach d T V) : T.take d = V.take d := by
  induction e with
  | refl => rfl
  | tail _ h ih =>
    rw [ih];cases h with
    | take _ l => exact take_take _ l
    | copy _ p l y z => rw [term_eq p y z,term_cut p _ (l.trans p.left.le)]

theorem wide (e : Reach d T V) (l : d ≤ V.n) : d ≤ T.n := by
  have h := congrArg Table.n (stable e)
  rw [take_n,take_n] at h;omega

theorem original_near : source G 6 7 := by
  rw [← original];exact Blocks.near 0 0 6 (by decide) (by rw [Blocks.shape];decide)

theorem RowStack.link (o : RowStack source 7 T s) (q : Valid T s) : Linked T 6 T.n := by
  induction o with
  | empty w => intro i l r;omega
  | @add T a s l b _ ih =>
    cases q;rename_i _ r c m
    have h : col T a G 6 := by rw [b];exact original_near
    intro i y z
    rcases lt_trichotomy i a with u|rfl|u
    · exact (take_bit.mp (ih m y (lt_min u z))).2
    · exact h
    exact Table.trans h (c.linked u z) le_rfl

theorem start_rank : wt 7 source = 1 := by
  rw [wt_blank (show source.n = 7+1 from Zero.root.1) le_rfl
    (fun {_ _} l h => l.not_gt (Table.lt h)),wt_empty (by rw [take_n];omega),Order.succ_eq_add_one,zero_add]

structure Base (T : Table) : Prop where
  head : T.take 8 = source
  link : Linked T 6 T.n

theorem keep8 (r : Reach 7 T V) (h : 0 < wt 7 T) : T.take 8 = V.take 8 := by
  induction r with
  | refl => rfl
  | @tail U V y e ih =>
    have m : 7 < U.n := by
      by_contra! o
      exact (h.not_ge ((monotone y le_rfl).trans_eq (wt_empty o)))
    rw [ih];cases e with
    | take _ _ => rw [take_n] at m;exact take_take _ (by omega)
    | copy _ p l u v => rw [term_eq p u v,term_cut p _ (by have := p.left;omega)]

theorem Window.base (w : Window 0 T) (h : 0 < wt 7 T) : Base T := by
  obtain ⟨i,p⟩ := w
  change Reach 7 T _ at p
  have e := keep8 p h
  rw [Blocks.B,term_cut _ _ (by decide : 8 ≤ 8+0*3),← term_zero (Blocks.pk 0),← Blocks.B,original] at e
  obtain ⟨_,_,o,q,_⟩ := descend (n:=0) (i:=i) p
  rw [original] at o
  exact ⟨e,o.link q⟩
end R5ZChainContinue
