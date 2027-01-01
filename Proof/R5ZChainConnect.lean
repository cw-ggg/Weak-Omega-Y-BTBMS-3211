import R5ZCheckDrops
import R5ZChainCopy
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

theorem first_row (r n u : ℕ) : R5ZCheck.Drops.series (R5ZCheck.Drops.M r) (R5ZCheck.Drops.M r + R5ZCheck.Drops.H r)
    (R5ZCheck.Drops.V r) (R5ZCheck.Drops.W r) n (u*stride (r+1)) =
    (List.range n).flatMap (fun i => triple (r+1) (u+i)) := by
  have e : R5ZCheck.Drops.W r = stride (r+1) := by
    have := hb (r+1)
    change r+6 + 2*H (r+1) - 2*(r+1) - 2 = 2*H (r+1)-(r+1)+3;omega
  have f : R5ZCheck.Drops.M r = r+1+5 := rfl
  have g : R5ZCheck.Drops.H r = H (r+1) := rfl
  have y : R5ZCheck.Drops.V r = Vlast (r+1) := rfl
  rw [f,g,y,e]
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    change _ :: _ :: _ :: R5ZCheck.Drops.series _ _ _ _ n (u*stride (r+1)+stride (r+1)) = _
    rw [← Nat.succ_mul,ih]
    simp only [triple,Nat.add_zero,List.cons_append,List.nil_append]
    congr 3
    congr 1;funext i;simp [show u+i.succ = u.succ+i by omega]

def rest (r s : ℕ) := R5ZCheck.Drops.series (R5ZCheck.Drops.A r) (R5ZCheck.Drops.A r+R5ZCheck.Drops.P r) (R5ZCheck.Drops.C r)
    (R5ZCheck.Drops.S r) (s+1) 0 ++ [R5ZCheck.Drops.U r s,R5ZCheck.Drops.U r s+R5ZCheck.Drops.Q r,
    R5ZCheck.Drops.U r s+2*R5ZCheck.Drops.Q r-3*r,R5ZCheck.Drops.U r s+2*R5ZCheck.Drops.Q r-3*r+R5ZCheck.Drops.G r+1]

theorem attach (r s : ℕ) : R5ZCheck.Drops.word r s = bridgeWord (r+1) s (r+5) ++ rest r s := by
  have a := first_row r (s+1) 0
  simp only [Nat.zero_mul,Nat.zero_add] at a
  have b : R5ZCheck.Drops.W r = stride (r+1) := by
    have := hb (r+1)
    change r+6 + 2*H (r+1) - 2*(r+1) - 2 = 2*H (r+1)-(r+1)+3;omega
  rw [R5ZCheck.Drops.word,a,b];simp only [bridgeWord,sequence,List.append_assoc];rfl

theorem reached (r s : ℕ) : ∃ y : GeneratedExpr, (R5ZCheck.Drops.word r s).take (10+s*3) = y.val.val := by
  obtain ⟨y,h⟩ := anchor_reached (r+1) s
  have a : (bridgeWord (r+1) s (r+5)).length = 10+s*3 := by
    rw [bridgeWord,List.length_append,← formula];change len (branch (r+1) s).val + 2 = _
    rw [width];omega
  refine ⟨y,?_⟩;rw [attach,← a,List.take_left,h]

theorem brackets (d s v : ℕ) (x : List ℕ) : (branch d s).val.val < bridgeWord d s v ++ x ∧
    bridgeWord d s v ++ x < (branch d (s+1)).val.val := by
  rw [formula,formula,bridgeWord,append_triple,List.append_assoc]
  constructor
  · nth_rw 1 [← List.append_nil (sequence d s)];exact List.Lex.append_left _ .nil _
  have z : endVal d s+2 < d+5+(s+1)*stride d := by
    rw [Nat.succ_mul];unfold endVal;have := hb d;unfold Vlast stride;omega
  exact List.Lex.append_left _ (.rel z) _

theorem sandwich (r s : ℕ) : (branch (r+1) s).val.val < R5ZCheck.Drops.word r s ∧
    R5ZCheck.Drops.word r s < (branch (r+1) (s+1)).val.val := by
  rw [attach];exact brackets (r+1) s _ _
end Connect
end
end R5ZChain
