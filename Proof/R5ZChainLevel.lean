import R5ZChainSeams
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Leaf
variable {d k : ℕ} {s : Expr}

theorem level_desc (f : s.val = sequence d n ++ [endVal d n+2+k]) (b : k ≤ d+1) :
    Level (code s) (8+n*3) k := by
  have w : (sequence d n).length = 8+n*3 := by rw [← formula];exact width d n
  induction b using Nat.decreasingInduction generalizing s with
  | self =>
    have g : d+5+(n+1)*stride d = endVal d n+2+(d+1) := by
      rw [Nat.succ_mul];unfold endVal;have := hb d;unfold Vlast stride;omega
    have p := level_at d (n+1)
    rw [show 5+(n+1)*3 = 8+n*3 by omega,← board] at p
    apply p.shift (n:=8+n*3+1) _ (by omega)
    have z : (sequence d n ++ [endVal d n+2+(d+1)]).length = 8+n*3+1 := by rw [List.length_append,w];rfl
    rw [← z]
    apply code_front (tail:=[]) (tail':=[d+5+H d+(n+1)*stride d,Vlast d+(n+1)*stride d])
    · rw [f,List.append_nil]
    rw [formula,append_triple,triple,g,List.append_assoc];rfl
  | of_succ k a ih =>
    obtain ⟨y,v⟩ := between d n (endVal d n+2+(k+1)) (by omega) (by omega)
    have u := ih v
    have t := lower_code (s:=y.val) (t:=s) v (by omega) (by rw [f,show endVal d n+2+(k+1)-1 = endVal d n+2+k by omega])
    rw [w] at t
    obtain ⟨h,i,r,j⟩ := t
    obtain ⟨rfl,rfl⟩ := r.unique u.peak
    have e : Same (code y.val) (tilesAt d n) (8+n*3) := by
      rw [← board,← w];exact code_front v (tail':=[]) (by rw [formula,List.append_nil])
    have z := (e.restrict (by omega : 8 ≤ 8+n*3)).trans (R5Series.term_pre _ _)
    rw [← j];exact u.decr (fun ⦃_ _⦄ q => mid d ((z (by decide : 4 < 8)).mp q))

theorem closing_level (d n : ℕ) : Level (cover d n) (8+n*3) 0 := by
  obtain ⟨y,v⟩ := between d n (endVal d n+2+0) (by omega) (by omega)
  have w : (sequence d n ++ [endVal d n+2+0]).length = 8+n*3+1 := by
    rw [List.length_append,← formula];exact congrArg (·+1) (width d n)
  have b : Same (cover d n) (code y.val) (8+n*3+1) := by
    rw [← w];apply code_front (tail:=[d+5]) (tail':=[])
    · rw [bridge_eq,bridgeWord,List.append_assoc];rfl
    rw [v,List.append_nil]
  exact (level_desc v (by omega)).shift b (Nat.lt_succ_self _)

theorem closing (d n : ℕ) : (cover d n).Peak (8+n*3) L 4 := (closing_level d n).peak
end Leaf
end
end R5ZChain
