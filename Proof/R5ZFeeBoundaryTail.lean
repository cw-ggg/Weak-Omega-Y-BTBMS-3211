import R5ZFeeBoundaryExample
/-! 稳定内头的实副列和普通尾。检查整数冠程序的读写以及尾部严格记录的恢复。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open Cantor
noncomputable section

theorem primitive_four : CrownThin.primitive [1,2,4] = [1,2,4] := by
  obtain ⟨s,a,h,b,_⟩ := Cantor.Small.head 0
  change s.val = [1,2,4] at a
  obtain ⟨_,z,r⟩ := Letter.crown_four h b (by rw [a];rfl)
  rw [←a];exact CrownThin.primitive_eq (Thin.Head.block (.inr h))
    (((Letter.loop_inverse z).mp ((Letter.direct_strong z).mpr r)).2.2)

def leaf (v : List ℕ) (n : ℕ) : Weak.Pack := ⟨Form.atom v,n+1,Nat.succ_pos n⟩

theorem log_four : Weak.thinLog CrownThin.primitive [1,2,4] = leaf [1,2,4] 2 := by
  change leaf (CrownThin.primitive [1,2,4]) 2 = _
  rw [primitive_four]

theorem cnf_four : Weak.cnf CrownThin.primitive [1,2,4] = leaf [1,2,4] 4 := by
  change leaf (CrownThin.primitive [1,2,4]) 4 = _
  rw [primitive_four]

theorem arithmetic :
    Weak.expand StrongRun.strong CrownThin.crown (Weak.thinLog CrownThin.primitive [1,2,4]) = [1,2,4] ∧
    Weak.thin StrongRun.strong (Weak.cnf CrownThin.primitive [1,2,4]) = [1,2,4] := by
  rw [log_four,cnf_four];exact ⟨rfl,rfl⟩

def rawTail : Word := [[entry 2 ground],[entry 3 (Cert.single 3 0)]]

theorem stable_tail : ∃ t : Expr, t.val = [1,2,4,10,35,60,61,63] ∧
    Site (code t) 3 5 8 ∧ ¬ pricePlus (code t) 4 ∧
    unbillAll (quoteBody (code t) (original.fill (code t)) 4) = [toLex ([],rawTail)] ∧
    moveWord 2 3 rawTail = rows (code t) 6 8 ∧
    1 :: ((t.val.drop 6).map fun n => n-60+1) = [1,2,4] := by
  obtain ⟨_,t,a,_,_,_,b,c,_,d,h⟩ := Cert.live_charge
  obtain ⟨u,g,_,_,r⟩ := Cert.live_grid
  obtain rfl := Subtype.ext (a.trans g.symm)
  refine ⟨t,a,c,b,d.trans (h _),?_,by rw [a];rfl⟩
  rw [rows_cons (by decide),rows_cons (by decide),r _ (by decide),r _ (by decide)];rfl

def placed (i : ℕ) := if i < 2 then i else i+2

def rebuild (j : ℕ) : List Cert.Cell := (((Cert.smaller (j-2)).filter fun z => decide (2 ≤ z.2)).map
    fun z => (z.1.map placed,placed z.2)) ++ Cert.table true 4

theorem restored {s : Expr} (a : s.val = Cert.full true) (j : ℕ) (l : 5 ≤ j) (b : j < 9) :
    ∀ h i, (code s) h i j ↔ (h,i) ∈ rebuild j := by
  obtain ⟨v,e,g,_⟩ := Cert.actual_grid true
  obtain rfl := Subtype.ext (a.trans e.symm)
  have t : ∀ j ∈ List.range' 5 4, Cert.table true j = rebuild j := by decide +kernel
  intro h i
  rw [g,Cert.bit,t _ (List.mem_range'_1.mpr ⟨l,by omega⟩)]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
