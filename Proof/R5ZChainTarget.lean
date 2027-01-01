import R5ZChainBare
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Small

def tailWord (n : ℕ) := bridgeWord 0 n 5 ++ [8,10]

theorem ten (n : ℕ) : ∃ y : GeneratedExpr, y.val.val = tailWord n := by
  obtain ⟨y,h,l⟩ := OmegaY.PTO.lower_to (s:=eleven n) (front:=(eight n).val)
    (last:=11) rfl (by decide : 0 < 10) (by decide)
  obtain ⟨k,g⟩ := standard n
  refine ⟨⟨y,k,g.trans (.of_desc l)⟩,?_⟩
  change y.val = _;rw [h,tailWord,← bridge_eq 0 n]
  change ((bridgeNode 0 n).val.val ++ [8]) ++ [10] = _
  rw [List.append_assoc];rfl

theorem digits (n : ℕ) : tailWord n =
    [1,3,8,9,2] ++ ((List.range (n+1)).flatMap (fun j => [5+19*j,13+19*j,21+19*j]) ++
      [23+19*n,5,8,10]) := by
  have e : triple 0 = fun j => [5+19*j,13+19*j,21+19*j] := by
    funext j;unfold triple;rw [Nat.mul_comm j];rfl
  have f : endVal 0 n + 2 = 23+19*n := by
    change 21 + n*19 + 2 = _;omega
  simp only [tailWord,bridgeWord,sequence,f,e,List.append_assoc];rfl

theorem bracket (n : ℕ) : (branch 0 n).val.val < tailWord n ∧
    tailWord n < (branch 0 (n+1)).val.val := by
  rw [tailWord,bridgeWord,List.append_assoc,formula,formula,append_triple]
  constructor
  · nth_rw 1 [← List.append_nil (sequence 0 n)];exact List.Lex.append_left _ .nil _
  have z : endVal 0 n + 2 < 5+(n+1)*stride 0 := by
    change 21+n*19+2 < 5+(n+1)*19;omega
  exact List.Lex.append_left _ (.rel z) _
end Small
end
end R5ZChain
