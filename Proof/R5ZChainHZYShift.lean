import R5ZChainHZYBlocks
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChain.HZY.Blocks
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
open R5Series (G minG)
open scoped Classical
noncomputable section
variable {n i j : ℕ} {W : Weight}

theorem shift (w : Law (B n (i+1)) W (B n (i+1)).n) (a : 4 ≤ j) (b : j < (B n i).n) :
    fee W (col (B n (i+1)) (j+(4+n*3))) = fee W (col (B n (i+1)) j) + (20+19*n) := by
  have q : (B n (i+1)).n = (B n i).n+(4+n*3) := by rw [shape,shape,Nat.succ_mul];omega
  induction j, a using Nat.le_induction with
  | base =>
    have z : 8+n*3 ≤ (B n i).n := by rw [shape];omega
    have t := (front n (i+1)).restrict (by omega : 8 ≤ 8+n*3) |>.trans (R5Series.term_pre _ _)
    have y : Anchor (B n (i+1)) 4 := fun ⦃_ _⦄ e => mid 0 ((t (by decide : 4 < 8)).mp e)
    have m := y.Gweight w (by omega)
    have v := cycle w le_rfl b
    have h : fee W (col (B n (i+1)) 4)+1 = 2 := by
      rw [t.colEq (by decide : 4 < 8)]
      exact actual_fee (by decide) (by change 4 < 9;decide) rfl (w.same t.symm (by omega)) (by decide)
    have f : fee W (col (B n (i+1)) (7+n*3))+1 = endVal 0 n := by
      have g := front n (i+1);rw [← board] at g
      rw [g.colEq (by omega : 7+n*3 < 8+n*3)]
      exact actual_fee (by omega) (by rw [width];omega) (by rw [formula,end_sequence])
        (w.same g.symm (by omega)) (by omega)
    have u := successive w (i:=7+n*3) (by omega) (near _ _ _ (by omega) (by omega))
    rw [show 7+n*3+1 = 4+(4+n*3) by omega] at u
    change _ = 21+n*19 at f;omega
  | succ j a ih =>
    have u := successive w (i:=j) (by omega) (near _ _ _ a (by omega))
    have v := successive w (i:=j+(4+n*3)) (by omega) (near _ _ _ (by omega) (by omega))
    have m := cycle w (by omega) b
    have f := ih (by omega)
    rw [show j+(4+n*3)+1 = j+1+(4+n*3) by omega] at v
    omega
theorem board_eq (n i : ℕ) : R5Series.board (child (left n) i) = B n i := physical _ _ _ _


theorem read (a : 4 ≤ j) (b : j < (child (left n) i).val.val.length) :
    (child (left n) (i+1)).val.val[j+(4+n*3)]? =
      ((child (left n) i).val.val[j]?).map (·+(20+19*n)) := by
  have p : j < (B n i).n := by rw [← board_eq,R5Series.board,code_n];exact b
  have t : Same (B n i) (B n (i+1)) (B n i).n := by
    rw [B,R5Series.term_n,← R5Series.term_head (pk n) i];exact take_same _ _
  have q : (B n (i+1)).n = (B n i).n+(4+n*3) := by rw [shape,shape,Nat.succ_mul];omega
  obtain ⟨W,w⟩ := supply (B n (i+1)) (B n (i+1)).n
  have m := shift w a p;rw [← t.colEq p] at m
  have r := w.same t (by omega)
  have c : j+(4+n*3) < (child (left n) (i+1)).val.val.length := by
    rw [left,child_length,Nat.succ_mul];rw [shape] at p;omega
  rw [← board_eq,← board_eq,R5Series.board,R5Series.board] at m
  rw [← board_eq,R5Series.board] at w r
  have u := actual_fee (s:=(child (left n) (i+1)).val) (by omega) c (List.getElem?_eq_getElem c) w
    (by rw [code_n];exact c.le)
  have v := actual_fee (s:=(child (left n) i).val) (by omega) b (List.getElem?_eq_getElem b) r
    (by rw [code_n];exact b.le)
  rw [List.getElem?_eq_getElem c,List.getElem?_eq_getElem b,Option.map_some,← u,← v,m,add_right_comm]
end
end R5ZChain.HZY.Blocks
