import R5ZChainZeroArms

/-! 总接口。仅末两条上界推论需要尚未构造的显示关系。 -/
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

theorem family (n : ℕ) (s : List ℕ) (l : s.length ≤ n) :
    R5Translator.EqualRank Y.val.val X.val.val ∧
    R5Translator.EqualRank (walkY (ch Y n) s).val.val (walkB (child X n) s).val.val ∧
    R cap < R X ∧ R X < R C ∧ R X < rho (branch 0 0) :=
  ⟨⟨Y,X,rfl,rfl,equal.equal⟩,paths n s l,previous_sup.trans_lt (chain.1.trans chain.2.1),
    chain.2.2.1.trans order.2.1,chain.2.2.2.2⟩

theorem paid_corner : ∃ z y : Cut, R z < R (child C 5) ∧ R y ≤ R (child z 0) ∧
    (code (child y 0)).columns = grand 0 0 ∧
    wt 4 (B (ch (arm 0) 0)) < R A ∧ R A < R (child y 0) := by
  obtain ⟨z,p,r,_⟩ := zero_series
  obtain ⟨y,_,l,k⟩ := second p 0
  obtain ⟨b,_,q,_⟩ := k 0
  obtain ⟨_,e,m,h,f⟩ := small
  exact ⟨z,y,r,l,q,by rw [e];exact low m h f,order.1.trans_le (lower (x:=child C 1) b.2.2)⟩

theorem grand_bound {P : Table → Expr → Prop} (p : Arms P)
    (f : ∀ n m, 0 < n+m → Paid (B (ch (arm n) m)) ∨ P (B (ch (arm n) m)) (Expr.ofColumns (grand n m))) :
    rho (branch 0 0) < R (child C 5) := by
  obtain ⟨t,q,l,_⟩ := zero_series
  have g := row_rank 0;rw [row_zero] at g
  rw [← g,wt_limit root.2 root.1 (by decide)]
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) l
  intro n
  rw [← R5Series.native _ root.1]
  change wt 4 (B (arm n)) ≤ _
  obtain ⟨y,_,u,k⟩ := second q n
  rw [wt_limit (tip n) (by rw [arm_size];omega) (by omega)]
  refine le_trans (Ordinal.iSup_le ?_) (u.trans (R5PointAnchor.smaller (by simp [q.permit.code_eq,fire]) _).le)
  intro m
  obtain ⟨r,d,h,v,b⟩ := k m
  rw [← R5Series.native _ (by rw [arm_size];omega)]
  rcases Nat.eq_zero_or_pos (n+m) with a|a
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp a
    exact (small.close r).le.trans b.le
  rcases f n m a with paid|o
  · exact (paid.close r).le.trans b.le
  refine (p.price (z:=child y m) ⟨r,by omega⟩ ?_).trans b.le
  have c : code (child y m) = Expr.ofColumns (grand n m) := by
    apply Raw.Scope.cols_inj;rw [TBMSY.Band.list_columns,h]
  rw [c];exact o

theorem total {P : Table → Expr → Prop} {Q : ℕ → Table → Expr → Prop}
    (p : Arms P) (f : ∀ n m, 0 < n+m → Paid (B (ch (arm n) m)) ∨ P (B (ch (arm n) m)) (Expr.ofColumns (grand n m)))
    (u : ∀ j, Continues j (Q j))
    (g : ∀ i j, Reserve 0 i j → ∀ k a s b t, Ticket (terminal 0 i k) j a s b t → s.length+7 ≤ a →
      Q j (B (gate 0 i k)) (Expr.ofColumns (output j b 1))) :
    rho (branch 0 0) < R C ∧ rho (left 0) ≤ R C := by
  have e := (grand_bound p f).trans (R5PointAnchor.smaller Cap.active.ne _)
  refine ⟨e,?_⟩
  rw [left,← Blocks.cofinal _ _ (by decide)]
  apply Ordinal.iSup_le;intro i
  suffices z : rho (row 0 i) < R C from z.le
  induction i with
  | zero => rw [row_zero];exact e
  | succ i ih =>
    obtain ⟨j,l,o⟩ := Payment.room ih
    exact (next_bound (u _) o (g i j ⟨l,o⟩)).trans_lt (R5PointAnchor.smaller Cap.active.ne _)
end
end R5ZChain.HZY.Zero
