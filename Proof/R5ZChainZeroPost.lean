import R5ZChainZeroLocal

/-! 第一次高步之后，左右实际支的列数、前缀及普通严格界。 -/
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

def Frame (j : ℕ) (T : Table) (b : Expr) := 4 ≤ T.n ∧ b.columns.length + 3 ≤ j + T.n ∧
  (Cap.prefixB j).columns <+: b.columns

theorem starts (j : ℕ) : (Cap.prefixB j).columns <+: (Cap.prefixB (j+3)).columns := by
  have p (l : ℕ) : (Cap.prefixB l).columns <+: (Cap.prefixB (l+1)).columns := by
    rw [Cap.grow,TBMS.Native.Expr.columns];exact List.prefix_append _ _
  exact (p _).trans ((p _).trans (p _))

theorem Ticket.both (p : Ticket w j a s b t) (m : ℕ) :
    B (ch w m) = term p.source.2 m ∧ (B (ch w m)).n = a + m*(a-5) ∧
    (code (child t m)).columns = output j b m ∧
    (code (child t m)).columns.length = j+4+s.length+m*(s.length+2) ∧
    R (child C (j+3)) ≤ R (child t m) ∧ R (child t m) < R t := by
  have e := R5Series.native w p.source.1 p.source.2 m
  exact ⟨e,by rw [e,term_n,border],p.permit.reply _⟩

theorem Ticket.frame (p : Ticket w j a s b t) (l : s.length+7 ≤ a) (m : ℕ) :
    Frame j (B (ch w m)) (code (child t m)) := by
  obtain ⟨_,e,g,h,_⟩ := p.both m
  unfold Frame;rw [e,h]
  have z := Nat.mul_le_mul_left m (by omega : s.length+2 ≤ a-5)
  refine ⟨by omega,by omega,?_⟩
  rw [g];exact (starts _).trans (p.permit.ledger.facts.2.2.1.trans (List.prefix_append _ _))

theorem zero_series : ∃ t, Ticket (branch 0 0) 1 7 [] (Cap.prefixB 4) t ∧
    R t < R (child C 5) ∧ ∀ m,
    Frame 1 (B (ch (branch 0 0) m)) (code (child t m)) ∧
    (B (ch (branch 0 0) m)).n = 7+m*2 ∧ (code (child t m)).columns.length = 5+m*2 ∧
    R (child C 4) ≤ R (child t m) ∧ R (child t m) < R t := by
  obtain ⟨t,p⟩ := zero
  refine ⟨t,p,p.permit.bound,fun m => ?_⟩
  obtain ⟨_,e,_,h,o⟩ := p.both m
  exact ⟨p.frame (by decide) m,e,h,o⟩

theorem positive_series (l : Order.succ (rho (row 0 i)) < R (child C j)) (k : ℕ) :
    ∃ a s b t, Ticket (terminal 0 i k) j a s b t ∧ s.length+7 ≤ a ∧
      (∀ m, Frame j (B (ch (terminal 0 i k) m)) (code (child t m))) ∧
      R (child t 1) < R (child C (j+4)) := by
  obtain ⟨a,s,b,t,z,p,_,_,_,e,d,q⟩ := positive l k
  have h := floors d (by simp)
  have m := p.source.1
  have y := e.data.1
  have r := slots q h (by omega)
  rw [List.length_cons] at r
  exact ⟨_,_,_,_,p,by omega,p.frame (by omega),((p.permit.reply 1).2.2.2).trans p.permit.bound⟩
end
end R5ZChain.HZY.Zero
