import R5ZFeeRelativeGrid
import R5ZRaisedYDescent
/-! 实头的许可、入口和全表逆读反例。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}

def head (p : Bool) := (full p).drop 2

theorem real (p : Bool) : R5ZZoneYRun.RealHead (head p) := by
  obtain ⟨s,e,_,l,_⟩ := actual_grid p
  have f : s.val = 1 :: 2 :: head p := by rw [e];cases p <;> rfl
  have a : R5ZZoneYRun.HeadShape (head p) := by
    refine ⟨(head p).tail,by cases p <;> rfl,?_⟩
    unfold R5ZZoneYRun.Above;cases p <;> decide
  obtain ⟨z,k,t⟩ := a
  exact ⟨⟨⟨_,k,fun i m => lt_trans (by decide) (t i m)⟩,s,f,l⟩,_,k,t⟩

theorem reach (p : Bool) : ∃ s ds, Letter.Epsilon s ∧ Letter.Entry s ds ∧ head p ∈ ds ∧
    R5ZZoneYRun.treeHead (head p) = head p ∧ R5ZZoneYRun.names (head p) = [] := by
  obtain ⟨ds,b,m⟩ := R5ZYZone.internal_permitted (real p).1
  obtain ⟨s,⟨k,j⟩,_⟩ := Letter.entry_image.mp b
  exact ⟨s,ds,k,j,m,by cases p <;> rfl,by cases p <;> rfl⟩

theorem stable : Outer.Y.Candidate (head true).tail := by
  refine ⟨by decide,?_⟩
  change Outer.Y.good _ [11,19,31,62,93,102]
  simp only [Outer.Y.good];decide +kernel

theorem witness (p : Bool) {s : Expr} (e : s.val = full p) :
    Local (code s) 2 ∧ ¬ Inactive (code s) ∧ ¬ Actual (code s) original ∧
    ∀ x, (code s) publicRow 2 x ↔ x = 3 := by
  obtain ⟨u,t,b,l,a⟩ := actual_grid p
  obtain rfl := Subtype.ext (e.trans t.symm)
  have one : records (code s) 6 = [entry 5 (single 5 1)] := by rw [a 6 (by decide)];cases p <;> decide +kernel
  have two : records (code s) (6+1) = mirror 6 5 (single 5 1) := by
    rw [a _ (by decide)];cases p <;> decide +kernel
  have three : records (code s) (6+2) = [entry (6+1) ground,entry 4 secondRow] := by
    rw [a _ (by decide)];cases p <;> decide +kernel
  have active : ∀ x, (code s) publicRow 2 x ↔ x = 3 := by
    intro x
    by_cases y : x < 9
    · rw [b,bit]
      have v : ∀ x ∈ List.range 9, (publicRow,2) ∈ table p x ↔ x = 3 := by cases p <;> decide +kernel
      exact v x (List.mem_range.mpr y)
    refine iff_of_false (fun h => y ?_) (by omega)
    have z := Table.bound h
    rw [code_n,len,e] at z
    cases p <;> exact z
  have d := Active.obstruction (code_order _) one (by decide) two three (by decide) (by decide)
    (by simp [publicAt,active]) (by simp [active])
  exact ⟨l,d.1,d.2,active⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
