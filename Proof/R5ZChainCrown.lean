import R5ZChainRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

def crown (k : ℕ) := 1+(k+1)*(k+2)*(k+6)/6

theorem crown_bound (k : ℕ) : 4*k+3 ≤ crown k := by
  have a : (4*k+2)*6 ≤ (k+1)*(k+2)*(k+6) := by
    cases k with
    | zero => decide
    | succ k => simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega
  unfold crown;omega

theorem crown_sum (k : ℕ) :
    (k+1) + (∑ d ∈ Finset.range (k+1), ((k+1-d)+d*(k+2-d))) + 1 = crown k := by
  let S := fun k => ∑ d ∈ Finset.range (k+1), ((k+1-d)+d*(k+2-d))
  have aux (i : ℕ) : (∑ d ∈ Finset.range (i+1), (1+d))*2 = (i+1)*(i+2) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ,Nat.add_mul,ih];simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega
  have eq : ((k+1)+S k)*6 = (k+1)*(k+2)*(k+6) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have e : S (k+1) = (S k + ∑ d ∈ Finset.range (k+1), (1+d)) + (1+(k+1)*2) := by
        unfold S
        rw [Finset.sum_range_succ,← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro d y;rw [Finset.mem_range] at y
          rw [show k+1+2-d = k+2-d+1 by omega,Nat.mul_add];omega
        simp
      rw [e];have := aux k;simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at * ;omega
  change k+1 + S k + 1 = _
  unfold crown;omega

theorem Stem.double {k : ℕ} (s : Stem A x k) (o : A.Ordered) (w : Law A W n) (l : x+1 < n) :
    fee W (clip A (x+1) (bare x k) (bare x k)) + 1 =
      fee W (col A (x+1)) + shell x * (k+2) + crown k - (k+1) := by
  have b : (baseSet x (x+1)).sum W = shell x * (k+2) := by
    by_cases t : x = 0
    · simp [baseSet,shell,t]
    exact baseSet_fee (s.weightG o w l t)
  have a := crown_sum k
  rw [clip_fee o (dest s.edge) le_rfl _ s.mem_rows,Finset.sum_union (Stem.rows_base _ _),b,
    floor_all (fun ⦃_ _⦄ p => s.bound p),Finset.sum_biUnion (by
      intro i _ j _ t;exact Stem.row_disjoint t),Finset.sum_congr rfl
      (fun d (t : d ∈ Finset.range (k+1)) => s.row_fee o w l (Nat.le_of_lt_succ (Finset.mem_range.mp t)))]
  omega
end
end R5ZChain
