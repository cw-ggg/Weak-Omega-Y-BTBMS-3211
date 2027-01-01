import R5ZChainSlope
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

theorem many_step (w : Law (tilesAt d n) W (tilesAt d n).n) (l : 5 ≤ i)
    (v : i+j*3 < (tilesAt d n).n) : fee W (col (tilesAt d n) (i+j*3)) =
      fee W (col (tilesAt d n) i) + j*stride d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at v ⊢
    rw [block_step w (by omega) v,ih (by omega),Nat.succ_mul,add_assoc]

theorem read_branch (w : Law (tilesAt d n) W (tilesAt d n).n) (l : 5 ≤ i)
    (v : i+j*3 < (tilesAt d n).n) : (branch d n).val.val[i+j*3]? =
      some (fee W (col (tilesAt d n) i) + 1 + j*stride d) := by
  rw [← board] at w v
  have b := v;rw [code_n] at b
  have a := actual_fee (by omega) b (List.getElem?_eq_getElem b) w v.le
  rw [board] at a w v
  rw [many_step w l v] at a
  rw [List.getElem?_eq_getElem b];congr 1;omega

def triple (d i : ℕ) := [d+5+i*stride d,d+5+H d+i*stride d,Vlast d+i*stride d]

def sequence (d n : ℕ) := [1,d+3,H d,H d+1,2] ++ (List.range (n+1)).flatMap (triple d)

theorem header (d n : ℕ) : (branch d n).val.val.take 8 = sequence d 0 := by
  have a : OmegaY.Expansion.Dynamics.take (branch d n).val 8 =
      OmegaY.Expansion.Dynamics.take (Z d) 8 := by
    apply code_injective
    rw [code_take,code_take,board]
    exact R5Series.term_cut _ _ le_rfl
  have e := congrArg Subtype.val a
  change (branch d n).val.val.take 8 = (word d).take 8 at e
  rw [e];simp [sequence,triple,word,List.range_succ]

theorem initial (d n j : ℕ) (b : j ≤ n) : (branch d n).val.val.take (8+j*3) = sequence d j := by
  induction j with
  | zero => exact header d n
  | succ j ih =>
    obtain ⟨W,w⟩ := supply (tilesAt d n) (tilesAt d n).n
    have y : 7+(j+1)*3 < (tilesAt d n).n := by rw [tilesAt,R5Series.term_n,border];omega
    obtain ⟨p,q,r⟩ := start_fee w
    have s := read_branch (j:=j+1) w (by decide : 5 ≤ 5) (by omega)
    have t := read_branch (j:=j+1) w (by decide : 5 ≤ 6) (by omega)
    have u := read_branch w (by decide : 5 ≤ 7) y
    rw [p,show 5+(j+1)*3 = 8+j*3 by omega] at s
    rw [q,show 6+(j+1)*3 = 8+j*3+1 by omega] at t
    rw [r,show 7+(j+1)*3 = 8+j*3+1+1 by omega] at u
    rw [show 8+(j+1)*3 = 8+j*3+1+1+1 by omega,List.take_add_one,List.take_add_one,
      List.take_add_one,ih (by omega),s,t,u,sequence,sequence,show List.range (j+1+1) = List.range (j+1) ++ [j+1] from List.range_succ,List.flatMap_append]
    simp [triple]

theorem formula (d n : ℕ) : (branch d n).val.val = sequence d n := by
  have a := initial d n n le_rfl
  rw [List.take_of_length_le (width d n).le] at a;exact a

theorem sequence_generated (d n : ℕ) : ∃ s : Expr, s.val = sequence d n ∧ Generated s :=
  ⟨_,formula d n,(branch d n).property⟩
end
end R5ZChain
