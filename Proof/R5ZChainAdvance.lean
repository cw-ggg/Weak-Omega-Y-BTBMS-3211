import R5ZChainAcross
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Connect

theorem reached_A (r s : ℕ) :
    ∃ y : GeneratedExpr, (R5ZCheck.Drops.word r s).take (11+s*3) = y.val.val ∧
      y.val.val = bridgeWord (r+1) s (r+5) ++ [R5ZCheck.Drops.A r] := by
  obtain ⟨y,f⟩ := Leaf.across (r+1) s r le_rfl
  have a : R5ZCheck.Drops.A r = H r + r + (r+1) + 7 := by change H r + 2*(r+1)+6 = _;omega
  rw [← a,show r+1+4 = r+5 by omega] at f
  have w : (bridgeWord (r+1) s (r+5) ++ [R5ZCheck.Drops.A r]).length = 11+s*3 := by
    simp only [bridgeWord,List.length_append,← formula,List.length_cons,List.length_nil]
    have y := width (r+1) s;unfold len at y;omega
  have t : ∃ xs, rest r s = [R5ZCheck.Drops.A r] ++ xs := by
    unfold rest;rw [R5ZCheck.Drops.series];simp
  obtain ⟨xs,h⟩ := t
  exact ⟨y,by rw [attach,h,← List.append_assoc,← w,List.take_left,f],f⟩
end Connect

namespace Leaf
open R5ZCheck.Chain (Group Legal)

theorem continuation {g : Group} {gs : List Group} {e : ℕ} (l : Legal (g::gs) e) :
    ∃ y : GeneratedExpr, y.val.val = block g gs e ++
      [crown (next gs e) + next gs e + g.1 + 5] := by
  have b : 0 < next gs e ∧ next gs e < g.1 := by
    cases gs with
    | nil => exact ⟨l.1,(l.2.2 g (List.mem_cons_self ..)).1⟩
    | cons h gs => exact ⟨l.1.trans (l.2.2 h (by simp)).1,(List.pairwise_cons.mp l.2.1).1 h (List.mem_cons_self ..)⟩
  have u := across (g.1-1) (g.2-1) (next gs e-1) (by omega)
  rw [H,Nat.sub_add_cancel b.1,show crown (next gs e)+(next gs e-1)+(g.1-1)+7 =
      crown (next gs e) + next gs e + g.1 + 5 by omega] at u
  exact u
end Leaf
end
end R5ZChain
