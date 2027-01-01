import R5ZChainHZYWindow
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Blocks
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (child rho)
open R5Series (G minG)
open OneY.Normalization (push)
open scoped Classical
noncomputable section
variable {n i j : ℕ} {W : Weight}
abbrev pk (n : ℕ) := (lvl n 0 (by decide)).peak
abbrev B (n i : ℕ) := R5Series.term (pk n) i

theorem front (n i : ℕ) : Same (B n i) (tilesAt 0 n) (8+n*3) := by
  refine (R5Series.term_pre _ _).trans ?_
  rw [← board,← width 0 n,R5Series.board]
  apply code_front (tail:=[endVal 0 n+2+0]) (tail':=[])
  · rw [slice_word,formula]
  rw [List.append_nil]

theorem last_edge (n : ℕ) : (pk n).down G (7+n*3) (8+n*3) := by
  have e := slice_word n 0 (by decide)
  have l : (sequence 0 n).length = 8+n*3 := by rw [← formula];exact width _ _
  obtain ⟨h,b⟩ := rising_edge (s:=(left n).val) (i:=7+n*3) (u:=endVal 0 n) (v:=endVal 0 n+2+0)
    (by omega) (by rw [len,left,e,List.length_append,l];simp)
    (by rw [left,e,List.getElem?_append_left (by omega),end_sequence])
    (by rw [left,e,List.getElem?_append_right (by omega),l,show 7+n*3+1-(8+n*3) = 0 by omega];rfl) (by omega)
  rw [show 7+n*3+1 = 8+n*3 by omega] at b
  rcases (lvl n 0 (by decide)).all b with rfl|⟨q,_⟩
  · exact ((pk n).lower_iff GL).mpr b
  omega

theorem shape (n i : ℕ) : (B n i).n = 8+n*3+i*(4+n*3) := by
  rw [B,R5Series.term_n,border,show 8+n*3-4 = 4+n*3 by omega]

theorem near (n i j : ℕ) (a : 4 ≤ j) (u : j+1 < (B n i).n) : B n i G j (j+1) := by
  induction i generalizing j with
  | zero =>
    rw [shape] at u
    apply (front n 0 (by omega : j+1 < 8+n*3)).mpr
    rcases a.eq_or_lt with rfl|a
    · apply (R5Series.term_pre _ _ (by decide : 5 < 8)).mpr
      exact Table.lower (fifth 0).edge (dest (R5ZChain.base 0).bit) (GL.trans (LH 0)).le
    exact adjacent 0 n j a (by rw [tilesAt,R5Series.term_n,border];omega)
  | succ i ih =>
    rcases lt_or_ge j (8+n*3) with l|l
    · rcases Nat.eq_or_lt_of_le l with h|h
      · obtain rfl : j = 7+n*3 := by omega
        rw [show 7+n*3+1 = 8+n*3 by omega] at u ⊢
        exact take_bit.mpr ⟨u.trans_eq (R5Series.term_n _ _),
          ((R5Series.tiles _ _).start (Nat.lt_succ_self _)).mpr (last_edge n)⟩
      exact (R5Series.term_pre (pk n) _ h).mpr ((R5Series.term_pre (pk n) _ h).mp (ih j a (by rw [shape];omega)))
    let t := j-(8+n*3-4)
    have m : 4 ≤ t := by unfold t;omega
    have z : t+1 < (B n i).n := by rw [shape,Nat.succ_mul] at u;rw [shape];unfold t;omega
    have d := (R5Series.periodic (pk n) i).carry z (ih t m z)
    rw [push_right m,push_right (by omega : 4 ≤ t+1),show t+(8+n*3-4) = j by unfold t;omega,
      show t+1+(8+n*3-4) = j+1 by unfold t;omega] at d
    exact d

theorem cycle (w : Law (B n (i+1)) W (B n (i+1)).n) (a : 4 ≤ j) (b : j < (B n i).n) :
    W (G,j+(4+n*3)) = W (G,j) := by
  have t : Same (B n i) (B n (i+1)) (B n i).n := by
    rw [B,R5Series.term_n,← R5Series.term_head (pk n) i];exact take_same _ _
  have q : (B n (i+1)).n = (B n i).n+(4+n*3) := by rw [shape,shape,Nat.succ_mul];omega
  have s : Slide (B n i) (B n (i+1)) 4 (4+n*3) (B n i).n := by
    rw [show 4+n*3 = 8+n*3-4 by omega];exact R5Series.periodic _ _
  have d := (low_only n i).invariant (by decide) s (w.same t (by omega)) w b
    (by rw [push_right a];omega) (le_refl G)
  rw [push_right a] at d;exact d
end
end R5ZChain.HZY.Blocks
