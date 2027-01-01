import R5ZChainPeriod
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d : ℕ}

theorem periodic_weight (w : Law (tilesAt d n) W (tilesAt d n).n)
    (l : 5 ≤ i) (v : i+3 < (tilesAt d n).n) : W (G,i+3) = W (G,i) := by
  cases n with
  | zero => rw [tilesAt,R5Series.term_n,border] at v;omega
  | succ n =>
    apply period w l
    rw [tilesAt,R5Series.term_n,border,Nat.succ_mul] at v
    rw [tilesAt,R5Series.term_n,border];omega

theorem many_weight (w : Law (tilesAt d n) W (tilesAt d n).n)
    (l : 5 ≤ i) (v : i+j*3 < (tilesAt d n).n) : W (G,i+j*3) = W (G,i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at v ⊢
    rw [periodic_weight w (by omega) v,ih (by omega)]

theorem start_fee (w : Law (tilesAt d n) W (tilesAt d n).n) :
    fee W (col (tilesAt d n) 5) + 1 = d+5 ∧
    fee W (col (tilesAt d n) 6) + 1 = d+5+H d ∧
    fee W (col (tilesAt d n) 7) + 1 = Vlast d := by
  have e : Same (tilesAt d n) (T d) 8 := R5Series.term_pre _ _
  have v := w.same e.symm (by rw [tilesAt,R5Series.term_n,border];omega)
  rw [e.colEq (by decide : 5 < 8),e.colEq (by decide : 6 < 8),e.colEq (by decide : 7 < 8)]
  exact ⟨actual_fee (by decide) (by change 5 < 9;decide) rfl v (by decide),
    actual_fee (by decide) (by change 6 < 9;decide) rfl v (by decide),
    actual_fee (by decide) (by change 7 < 9;decide) rfl v (by decide)⟩

def stride (d : ℕ) := 2*H d-d+3

theorem slope (w : Law (tilesAt d n) W (tilesAt d n).n) :
    W (G,5) + W (G,6) + W (G,7) = stride d := by
  have a : 7 < (tilesAt d n).n := by rw [tilesAt,R5Series.term_n,border];omega
  have e : Same (tilesAt d n) (T d) 8 := R5Series.term_pre _ _
  have v := w.same e.symm a
  have f : W (G,5) = d+3 := (fifth d).weightG (code_order _) v (by decide) (by decide)
  obtain ⟨g,h,k⟩ := start_fee w
  have u := successive w (by omega : 5+1 < (tilesAt d n).n) (adjacent d n 5 le_rfl (by omega))
  have y := successive w (by omega : 6+1 < (tilesAt d n).n) (adjacent d n 6 (by decide) (by omega))
  simp only [show 5+1 = (6:ℕ) from rfl,show 6+1 = (7:ℕ) from rfl] at u y
  have := hb d;unfold stride;unfold Vlast at k;omega

theorem block_step (w : Law (tilesAt d n) W (tilesAt d n).n) (l : 5 ≤ i)
    (v : i+3 < (tilesAt d n).n) : fee W (col (tilesAt d n) (i+3)) =
      fee W (col (tilesAt d n) i) + stride d := by
  have sum : W (G,i) + W (G,i+1) + W (G,i+2) = stride d := by
    induction i, l using Nat.le_induction with
    | base => exact slope w
    | succ i l ih =>
      have a := periodic_weight w l (by omega : i+3 < (tilesAt d n).n)
      have b := ih (by omega)
      change W (G,i+1) + W (G,i+2) + W (G,i+3) = stride d
      omega
  have a := successive w (by omega) (adjacent d n i l (by omega))
  have b := successive w (by omega) (adjacent d n (i+1) (by omega) (by omega))
  have c := successive w v (adjacent d n (i+2) (by omega) v)
  have t := periodic_weight w l v
  rw [show i+1+1 = i+2 from rfl] at b
  rw [show i+2+1 = i+3 from rfl] at c
  omega
end
end R5ZChain
