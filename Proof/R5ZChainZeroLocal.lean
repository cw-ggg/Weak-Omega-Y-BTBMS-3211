import R5ZChainZeroOffers

/-! 用第 4 列以后的局部步验证入口，无需比较前冠。 -/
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

theorem floor_stack (p : 7 ≤ a) (l : ∀ i ∈ s, 7 ≤ i) (x n : ℕ) : ∀ i ∈ stack a x s n, 7 ≤ i := by
  induction n with
  | zero => simpa only [stack_zero,List.forall_mem_cons] using And.intro p l
  | succ n ih => rw [stack_succ,List.forall_mem_cons];exact ⟨by omega,ih⟩

theorem floors (e : Relation.ReflTransGen Segment.Step u v) (l : ∀ i ∈ v.2, 7 ≤ i) : ∀ i ∈ u.2, 7 ≤ i := by
  induction e with
  | refl => exact l
  | tail _ r ih =>
    apply ih;cases r with
    | erase => exact fun i m => l i (List.mem_cons_of_mem _ m)
    | inside => exact l
    | outside => exact floor_stack (l _ List.mem_cons_self) (fun i m => l _ (List.mem_cons_of_mem _ m)) _ _

theorem slots (u : Segment.Valid T s) (l : ∀ i ∈ s, 7 ≤ i) (w : 7 ≤ T.n) : s.length+7 ≤ T.n := by
  induction u with
  | nil => simpa using w
  | @cons T a s _ k _ _ ih =>
    rw [List.forall_mem_cons] at l
    have z := ih l.2 (by rw [take_n];omega)
    rw [take_n] at z;rw [List.length_cons];omega

theorem row_rank (i : ℕ) : wt 4 (B (row 0 i)) = rho (row 0 i) := by
  rw [row,Blocks.board_eq];exact (Segment.cut 0 i).2.1

theorem row_zero : row 0 0 = branch 0 0 := Subtype.ext (Subtype.ext ((Blocks.zero 0).trans zero_words.1.symm))

theorem local_out {k : ℕ} {v : GeneratedExpr} (d : Drain k v 7 w a) (p : Exposed w a)
    (c : Segment.Closed (B v) 7) (l : 7+1 < (B v).n) : wt 4 (B (ch v k)) < wt 4 (B (ch w 1)) := by
  cases d with
  | stop => omega
  | @run v w _ _ i _ z f _ _ r =>
    obtain ⟨u,e⟩ := branch_prefix c l k
    obtain ⟨j,h⟩ := r.keep f (by omega) u
    have m := p.1;have a := p.2.left
    have o : 4 ≤ (B (ch v k)).n := by
      obtain ⟨x,y⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (B v).n ≠ 0)
      obtain ⟨_,_,q⟩ := c.control y (by omega)
      rw [R5Series.native _ y q,term_n,border];omega
    rw [R5Series.native _ p.1 p.2]
    apply lt_of_eq_of_lt _ (wt_take o (by rw [term_n,border];omega : (B (ch v k)).n < (term p.2 1).n))
    rw [term_cut _ _ (by omega),h,e]

theorem local_le (T : Table) (d : ℕ) : wt d T ≤ wt 0 T := by
  induction T using (R5Series.wf d).induction with
  | h T ih =>
    apply wt_le;intro V e
    apply (ih V e).trans_lt
    apply lt_wt
    cases e with
    | take w _ => exact .take w (Nat.zero_le _)
    | copy w p _ c l => exact .copy w p (Nat.zero_le _) c l

theorem local_row (i : ℕ) : (⨆ k, wt 4 (B (gate 0 i k))) = rho (row 0 (i+1)) := by
  have q := Segment.active 0 i
  have e : Segment.Closed (B (row 0 (i+1))) 7 := q.1
  have l : 7+1 < (B (row 0 (i+1))).n := q.2
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (B (row 0 (i+1))).n ≠ 0)
  obtain ⟨_,_,p⟩ := e.control w (by omega)
  apply le_antisymm
  · apply Ordinal.iSup_le;intro k
    exact (local_le _ _).trans (by rw [core];exact (Segment.bounds _ _ _).2.le)
  rw [← row_rank,wt_limit p w (by rcases e.classify w (by omega) p with h|⟨_,h,_⟩ <;> omega)]
  apply Ordinal.iSup_le;intro k
  obtain ⟨a,r⟩ := end_at 0 i k
  rw [← R5Series.native _ w]
  exact (local_out r (endpoint r) e l).le.trans (Ordinal.le_iSup _ k)
end
end R5ZChain.HZY.Zero
