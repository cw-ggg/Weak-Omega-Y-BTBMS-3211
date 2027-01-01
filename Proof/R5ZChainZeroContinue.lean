import R5ZChainZeroPost

/-! 第一次拼接后的结构义务，限在固定前缀和列数约束下的局部原生步。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open TBMS.Native (Expr Column)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
open Segment Payment
noncomputable section
variable {T V : Table} {a x g j i n : ℕ} {s : List ℕ} {b : Expr} {z t y : Cut}

open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
local notation "B" => R5Series.board
variable {u v : State} {w : GeneratedExpr}

local notation "ch" => OmegaY.PTO.child

open TBMSY.BTBMS.NER

/-- 后续图须在预留前缀之后逐步支付。这里不预设两侧任何点的秩比较。 -/
structure Continues (j : ℕ) (P : Table → Expr → Prop) : Prop where
  step : ∀ {T V : Table} {b : Expr}, Frame j T b → P T b → Edge 4 V T →
    ∃ c, Relation.TransGen Raw.Step c b ∧ Frame j V c ∧ P V c

theorem Continues.price {P : Table → Expr → Prop} (p : Continues j P)
    (l : Frame j T (code z)) (e : P T (code z)) : wt 4 T ≤ R z := by
  induction T using (R5Series.wf 4).induction generalizing z with
  | h T ih =>
    apply wt_le;intro V f
    obtain ⟨c,k,d,r⟩ := p.step l e f
    obtain ⟨t,g,m⟩ := Height.written (z:=z) rfl k
    rw [← g] at d r
    exact (ih V f d r).trans_lt m

theorem zero_bound {P : Table → Expr → Prop} (p : Continues 1 P)
    (f : ∀ m, P (B (ch (branch 0 0) m)) (Expr.ofColumns (output 1 (Cap.prefixB 4) m))) :
    rho (branch 0 0) < R (child C 5) := by
  obtain ⟨t,q,l,s⟩ := zero_series
  have g := row_rank 0;rw [row_zero] at g
  rw [← g,wt_limit root.2 root.1 (by decide)]
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) l
  intro m
  have c : code (child t m) = Expr.ofColumns (output 1 (Cap.prefixB 4) m) := by
    apply Raw.Scope.cols_inj;rw [TBMSY.Band.list_columns];exact (q.both m).2.2.1
  rw [← R5Series.native _ root.1]
  exact (p.price (s m).1 (by rw [c];exact f m)).trans (s m).2.2.2.2.le

theorem next_bound {P : Table → Expr → Prop} (p : Continues j P)
    (l : Order.succ (rho (row 0 i)) < R (child C j))
    (f : ∀ k a s b t, Ticket (terminal 0 i k) j a s b t → s.length+7 ≤ a →
      P (B (gate 0 i k)) (Expr.ofColumns (output j b 1))) :
    rho (row 0 (i+1)) ≤ R (child C (j+4)) := by
  rw [← local_row];apply Ordinal.iSup_le;intro k
  obtain ⟨a,s,b,t,u,g,h,o⟩ := positive_series l k
  apply le_trans _ o.le
  have c : code (child t 1) = Expr.ofColumns (output j b 1) := by
    apply Raw.Scope.cols_inj;rw [TBMSY.Band.list_columns];exact (u.both 1).2.2.1
  exact p.price (h 1) (by rw [c];exact f k a s b t u g)

theorem bound {P : ℕ → Table → Expr → Prop} (p : ∀ j, Continues j (P j))
    (f : ∀ m, P 1 (B (ch (branch 0 0) m)) (Expr.ofColumns (output 1 (Cap.prefixB 4) m)))
    (g : ∀ i j, Reserve 0 i j → ∀ k a s b t, Ticket (terminal 0 i k) j a s b t → s.length+7 ≤ a →
      P j (B (gate 0 i k)) (Expr.ofColumns (output j b 1))) :
    rho (left 0) ≤ R C := by
  rw [left,← Blocks.cofinal _ _ (by decide)]
  apply Ordinal.iSup_le;intro i
  suffices z : rho (row 0 i) < R C from z.le
  induction i with
  | zero => rw [row_zero];exact (zero_bound (p _) f).trans (R5PointAnchor.smaller Cap.active.ne _)
  | succ i ih =>
    obtain ⟨j,l,o⟩ := Payment.room ih
    exact (next_bound (p _) o (g i j ⟨l,o⟩)).trans_lt (R5PointAnchor.smaller Cap.active.ne _)
end
end R5ZChain.HZY.Zero
