import R5ZChainZeroCast

/-! 零支无条件开始。正支在已供应内容秩时，对所有终点同时开始。 -/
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

theorem along (h : Relation.ReflTransGen Segment.Step u v) (q : Segment.Valid v.1 v.2)
    (d : Cover g v.1 v.2 (code z)) (l : Ledger j (code z) v.2.length) :
    ∃ t, R t ≤ R z ∧ Cover g u.1 u.2 (code t) ∧ Ledger j (code t) u.2.length := by
  induction h generalizing z with
  | refl => exact ⟨z,le_rfl,d,l⟩
  | tail _ e ih =>
    obtain ⟨y,r,m,p⟩ := track q d l e
    obtain ⟨t,h,b,c⟩ := ih (Segment.move q e).1 m p
    exact ⟨_,h.trans r.le,b,c⟩

theorem beginAt (l : Order.succ (mass T a) < R (child C j)) :
    ∃ z, R z < R (child C (j+4)) ∧ Cover (j+1) T [a] (code z) ∧ Ledger j (code z) 1 := by
  obtain ⟨x,e⟩ := Height.obtain_rank l
  obtain ⟨z,r,c,f,h⟩ := Payment.start (e.trans_lt l)
  refine ⟨z,r,?_,?_⟩
  · rw [f];exact .cons .nil (by rw [Cap.size];omega) e h
  rw [f];exact (Ledger.start _).push h

structure Ticket (w : GeneratedExpr) (j a : ℕ) (s : List ℕ) (b : Expr) (t : Cut) : Prop where
  source : Exposed w a
  permit : Launch j b t s.length
  rest : Cover (j+1) ((B w).take a) s b

theorem zero : ∃ t, Ticket (branch 0 0) 1 7 [] (Cap.prefixB 4) t := by
  have l : Order.succ (mass (B (branch 0 0)) 7) < R (child C 1) := by
    rw [mass,wt_empty root.1.le,Order.succ_eq_add_one,zero_add];exact knownD.1
  obtain ⟨z,r,c,k⟩ := beginAt l
  obtain ⟨b,t,p,_,h⟩ := launch c k r
  obtain ⟨cs,e,f,_⟩ := p.ledger
  have m : cs = [] := List.length_eq_zero_iff.mp f
  rw [m,List.append_nil] at e
  obtain rfl := TBMSY.BTBMS.NER.Raw.Scope.cols_inj e
  exact ⟨t,root,p,h⟩

theorem positive (l : Order.succ (rho (row 0 i)) < R (child C j)) (k : ℕ) :
    ∃ a s b t z, Ticket (terminal 0 i k) j a s b t ∧
      R t < R z ∧ R z < R (child C (j+4)) ∧ Receipt 0 i j k z ∧
      Drain k (row 0 (i+1)) 7 (terminal 0 i k) a ∧
      Relation.ReflTransGen Segment.Step (B (terminal 0 i k),a::s) (Blocks.B 0 (i+1),[7]) ∧
      Segment.Valid (B (terminal 0 i k)) (a::s) := by
  have m : Order.succ (mass (B (row 0 (i+1))) 7) < R (child C j) := by
    rw [row,Blocks.board_eq,show 7 = 7+0*3 by decide,Segment.value];exact l
  obtain ⟨z,r,c,h⟩ := beginAt m
  obtain ⟨a,e⟩ := end_at 0 i k
  have q := (leafs 0 i).1;rw [← Blocks.board_eq] at q
  obtain ⟨s,d⟩ := e.trace q
  obtain ⟨y,f,g,u⟩ := along (j:=j) d q c h
  obtain ⟨b,t,p,l',h'⟩ := launch g u (f.trans_lt r)
  have v := q
  have o : Segment.Valid (B (terminal 0 i k)) (a::s) := by
    have k : ∀ {a b : State}, Relation.ReflTransGen Segment.Step a b → Segment.Valid b.1 b.2 → Segment.Valid a.1 a.2 := by
      intro a b w;induction w with
      | refl => exact id
      | tail _ e ih => exact fun y => ih (Segment.move y e).1
    exact k d v
  rw [row,Blocks.board_eq] at d
  exact ⟨_,_,_,_,_,⟨endpoint e,p,h'⟩,l',f.trans_lt r,⟨a,s,e,d,o,g⟩,e,d,o⟩
end
end R5ZChain.HZY.Zero
