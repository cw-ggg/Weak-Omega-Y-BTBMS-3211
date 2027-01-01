import R5ZChainZeroSecond

/-! 第二次支付已落实到所有 n、m 个真实复制体，连同零指标。 -/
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

def grand (n m : ℕ) := (trunk n).columns ++ (List.range m).map
  (Payment.unit (4+n*2) (head (4+n*2)) (Payment.extra (trunk n) (head (4+n*2))))

theorem second (p : Ticket (branch 0 0) 1 7 [] (Cap.prefixB 4) z) (n : ℕ) :
    ∃ y : Cut, code y = stage n ∧ R y ≤ R (child z n) ∧ ∀ m,
    Frame 1 (B (ch (arm n) m)) (code (child y m)) ∧
    (B (ch (arm n) m)).n = 6+n*2+m ∧ (code (child y m)).columns = grand n m ∧
    (code (child y m)).columns.length = 4+n*2+m ∧ R (child y m) < R y := by
  obtain ⟨y,e,o⟩ := truncate p n
  have l := (base p n).1
  have a : (Cap.prefixB 1).columns <+: (trunk n).columns := by
    have b := (p.frame (by decide) n).2.2
    rw [(base p n).2,TBMS.Native.Expr.columns] at b
    have d := b.take (4+n*2)
    rw [List.take_of_length_le (by rw [Cap.size];omega : (Cap.prefixB 1).columns.length ≤ 4+n*2),
      ← l,List.take_left] at d
    exact d
  refine ⟨_,e,o,fun m => ?_⟩
  have f : (code (child y m)).columns = grand n m := by
    have q := Payment.cut (b:=trunk n) (by omega) (head (4+n*2)) m
    rw [l] at q
    rw [show code (child y m) = _ from R5PointAnchor.next_code (by rw [e];exact q),TBMSY.Band.list_columns];rfl
  have u : (code (child y m)).columns.length = 4+n*2+m := by
    rw [f,grand,List.length_append,l,List.length_map,List.length_range]
  have i : (B (ch (arm n) m)).n = 6+n*2+m := by
    rw [R5Series.native _ (by rw [arm_size];omega) (tip n),term_n,border,
      show 6+n*2-(5+n*2)=1 by omega,mul_one]
  refine ⟨⟨by omega,by omega,?_⟩,i,f,u,R5PointAnchor.smaller (by simp [e,stage]) _⟩
  rw [f];exact a.trans (List.prefix_append _ _)
end
end R5ZChain.HZY.Zero
