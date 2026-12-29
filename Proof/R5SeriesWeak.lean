import R5SeriesDiagonal
import R5PointWeakGeneral

/-! 在真实种子、三位词及其第二个孩子上计算控制根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open OmegaY.PTO (child b rho)
open R5PointWeak (y)
noncomputable section
variable {A B : Table} {x n k K : ℕ} {h g : Addr}

def board (s : GeneratedExpr) := code s.val
abbrev base (K : ℕ) := board (OmegaY.PTO.root K)

theorem core (s : GeneratedExpr) : wt 0 (board s) = rho s := by
  rw [wt_all,board,code_rank,OmegaY.Normalization.generated_rank]

theorem native (s : GeneratedExpr) (w : (board s).n = x+1) {a : ℕ}
    (p : (board s).Peak x h a) (n : ℕ) : board (child s n) = term p n := by
  rw [board,code_n] at w
  exact (result_of_tiles w p (tiles p n) (by rw [size_out];omega)).symm

theorem zero_blank (p : A.Peak x h 0) (t : p.down.Blank x) : h = G := by
  exact le_antisymm (le_of_not_gt fun u => t (p.edge_iff.mpr ⟨Loc.head _ _ _,u⟩)) (minG p.bit)

theorem zero_raise (p : A.Peak x h 0) (t : p.down.Peak x (bare 0 k) 0) : h = bare 0 (k+1) := by
  apply le_antisymm
  · exact le_of_not_gt fun u => (bare_mono _ (Nat.lt_succ_self k)).not_ge
      (t.high (p.edge_iff.mpr ⟨Loc.head _ _ _,u⟩)).1
  have a := (p.edge_iff.mp t.bit).2
  rcases (loc p.bit).atCol with v|⟨P,m,rfl,z⟩
  · exact (Nat.not_lt_zero _ (lt v)).elim
  have eq : P = .sky := z.resolve_right fun e => Nat.not_lt_zero _ (lt e)
  subst P
  exact (bare_mono _).monotone ((bare_mono _).lt_iff_lt.mp a)

theorem base_peak (K : ℕ) : (base K).Peak 1 (bare 0 K) 0 := by
  induction K with
  | zero =>
    let t : Expr := ⟨[1,1],.inr ⟨[1],rfl,by simp⟩⟩
    obtain ⟨h,a,p,v⟩ := lower_code (s:=(OmegaY.PTO.root 0).val) (t:=t)
      (front:=[1]) (last:=2) rfl (by decide) rfl
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.left)
    have f := zero_blank p (v.symm ▸ (at_one (s:=t) (front:=[1]) rfl))
    subst h; exact p
  | succ K ih =>
    obtain ⟨h,a,p,v⟩ := lower_code (s:=(OmegaY.PTO.root (K+1)).val)
      (t:=(OmegaY.PTO.root K).val) (front:=[1]) (last:=K+3) rfl (by omega) rfl
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.left)
    have f := zero_raise p (k:=K) (by rw [v];exact ih)
    subst h; exact p

theorem y_pre (K : ℕ) : (board (y K)).Same (base K) 2 :=
  code_front (front:=[1,K+2]) (tail:=[3]) (tail':=[]) (R5PointWeak.y_values K) rfl

theorem y_size (K : ℕ) : (board (y K)).n = 3 := by
  rw [board,code_n,len,R5PointWeak.y_values];rfl

theorem y_peak (K : ℕ) (l : 1 ≤ K) : (board (y K)).Peak 2 (bare 0 1) 0 ∧
    ∃ q : (board (y K)).Peak 2 (bare 0 1) 0, q.down.Peak 2 G 0 := by
  let s := (OmegaY.PTO.root K).val
  have r : 0 < len s := by exact Nat.succ_pos _
  obtain ⟨h,a,p,v⟩ := snoc_down r 0
  have u : a < 2 := p.left
  have b : a = 0 := by
    by_contra ne
    obtain rfl : a = 1 := by omega
    have t : 1 < len s := by exact Nat.lt_succ_self _
    have e := (p.left_iff (Nat.zero_lt_one)).mpr ((snoc_pre r 1 t).mpr (base_peak K).bit)
    rw [v] at e
    exact snoc_blank r e
  subst a
  have f := zero_blank p (by rw [v];exact snoc_blank r)
  subst h
  obtain ⟨g,i,q,w⟩ := lower_code (s:=(y K).val) (t:=snoc s r 1) (front:=[1,K+2])
    (last:=3) (R5PointWeak.y_values K) (by decide) rfl
  have qi : i < 2 := q.left
  obtain rfl : i = 0 := by
    by_contra ne
    obtain rfl : i = 1 := by omega
    have e := (q.left_iff Nat.zero_lt_one).mpr ((y_pre K (Nat.lt_succ_self 1)).mpr (base_peak K).bit)
    rw [w] at e
    exact (bare_mono 0 l).not_ge (p.high e).1
  have eq := zero_raise q (k:=0) (by rw [w];exact p)
  subst g
  have d : q.down.Peak 2 G 0 := by rw [w]; exact p
  exact ⟨q,q,d⟩

theorem py (K : ℕ) (l : 1 ≤ K) : (board (y K)).Peak 2 (bare 0 1) 0 := (y_peak K l).1

theorem py_down (l : 1 ≤ K) : (py K l).down.Peak 2 G 0 := (y_peak K l).2.choose_spec

theorem py_bits (l : 1 ≤ K) {i : ℕ} : (py K l).down h i 2 ↔ h = G ∧ i = 0 := by
  have p := py_down l
  constructor
  · intro t
    have eq := le_antisymm (p.high t).1 (minG t)
    exact ⟨eq,Nat.eq_zero_of_le_zero ((p.high t).2 eq)⟩
  rintro ⟨rfl,rfl⟩
  exact p.bit

end
end R5Series
