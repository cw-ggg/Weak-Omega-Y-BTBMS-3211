import R5ZChainLeafCover

/-! 叶串局部树与真实弱步的逐支关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (child rho)
open Ordinal
noncomputable section
variable {s : List ℕ} {a x n i : ℕ} {v : GeneratedExpr} {W : State}
local notation "B" => R5Series.board

theorem real_step (q : Valid (B v) s) (e : Step W (B v,s)) : ∃ i, W.1 = B (child v i) := by
  cases e with
  | inside h => cases q;rename_i _ _ c _;exact c.real h
  | outside w p n => exact ⟨n,(R5Series.native v w p n).symm⟩
  | @erase _ a _ w =>
    have l : len v.val = a+1 := (code_n _).symm.trans w
    refine ⟨0,?_⟩
    have h := zero_code v.val;rw [l,Nat.add_sub_cancel] at h;exact h.symm

theorem every (q : Valid (B v) (a::s)) (l : a+1 < (B v).n) (i : ℕ) :
    ∃ r, Step (B (child v i),r) (B v,a::s) := by
  cases q;rename_i _ _ c _
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (B v).n ≠ 0)
  obtain ⟨h,j,p⟩ := c.control w (by omega)
  rw [R5Series.native _ w p]
  rcases c.classify w (by omega) p with f|⟨rfl,rfl,_⟩
  · exact ⟨_,.inside (term_step p w f _)⟩
  exact ⟨_,.outside w p i⟩

theorem row_lt (n i : ℕ) : rho (row n i) < rho (left n) :=
  OmegaY.PTO.child_lt _ (by rw [left_word];simp) _

theorem complete (n : ℕ) {α : Ordinal.{0}} (h : α < rho (left n)) :
    ∃ i, ∃ v : GeneratedExpr, OmegaY.Expansion.Dynamics.Path (row n (i+1)).val v.val ∧
    Closed (B v) (7+n*3) ∧ (B v).take (8+n*3) = (Blocks.B n 0) ∧
    mass (B v) (7+n*3) = α := by
  rw [left,← Blocks.cofinal _ _ (by decide),Ordinal.lt_iSup_iff] at h
  obtain ⟨i,f⟩ := h
  have c : Closed (B (row n (i+1))) (7+n*3) := by rw [row,Blocks.board_eq];exact closed _ _
  have m : mass (B (row n (i+1))) (7+n*3) = rho (row n i) := by rw [row,Blocks.board_eq];exact value _ _
  obtain ⟨t,r,k,q,u⟩ := all_ranks c (f.le.trans_eq m.symm)
  refine ⟨i,t,r,k,?_,u⟩
  rw [show 8+n*3 = 7+n*3+1 by omega,q,show 7+n*3+1 = 8+n*3 by omega,row,Blocks.board_eq,
    Blocks.B,term_cut _ _ le_rfl,Blocks.B,term_zero]
end
end R5ZChain.HZY.Segment
