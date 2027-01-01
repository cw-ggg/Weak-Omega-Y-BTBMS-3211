import R5ZChainLevel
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
open OneY.Normalization (push)
open OmegaY.PTO (child)
open R5Series (term term_n term_pre periodic)

abbrev mirror (d n : ℕ) := child (bridgeNode d n) 1
abbrev panel (d n : ℕ) := code (mirror d n).val
abbrev cap (n : ℕ) := 13+6*n

theorem tiled (d n : ℕ) : panel d n = term (copy_peak d n) 1 :=
  R5Series.native (bridgeNode d n) (by rw [R5Series.board,code_n,cover_len]) (copy_peak d n) 1

theorem total (d n : ℕ) : len (mirror d n).val = cap n+1 := by
  rw [← code_n,← show panel d n = code (mirror d n).val from rfl,tiled,term_n,border]
  unfold cap;omega

theorem mirror_peak (d n : ℕ) : (panel d n).Peak (cap n) (bare (site n) 0) (site n) := by
  have t : 8+n*3 < (term (copy_peak d n) 0).n := by rw [term_n,border];omega
  have p := (closing d n).transport (B:=term (copy_peak d n) 0)
    (term_pre _ _ (Nat.lt_succ_self _)).symm
  have y := ((periodic (copy_peak d n) 0).restrict t).peak (Single.push (by omega : 4 < 8+n*3) _) p
  rw [push_right (by omega : 4 ≤ 8+n*3),push_at,Nat.add_sub_of_le (by omega : 4 ≤ 8+n*3+1),
    show 8+n*3+(8+n*3+1-4) = cap n by unfold cap;omega] at y
  change (term _ _).Peak _ (bare (push 4 (8+n*3+1-4) 4) 0) _ at y
  rw [push_at,Nat.add_sub_of_le (by omega : 4 ≤ 8+n*3+1)] at y
  rw [tiled];exact y

theorem slide (d n : ℕ) : (cover d n).Slide (panel d n) 4 (site n-4) (site n) := by
  rw [tiled]
  have v := periodic (copy_peak d n) 0
  rw [term_n,border,zero_mul,add_zero] at v
  exact v.source (term_pre _ _).symm

theorem high_end (d n : ℕ) (v : panel d n h i (cap n)) (b : site n < i) : h = G := by
  have e : push 4 (site n-4) (8+n*3) = cap n := by
    rw [push_right (by omega : 4 ≤ 8+n*3)];unfold site cap;omega
  rw [← e] at v
  obtain ⟨j,l,q⟩ := Span.push_range (by omega : 4 < 8+n*3) (Table.lt v)
  obtain ⟨_,g,t,z⟩ := (slide d n).back (Nat.lt_succ_self _) l q v
  have j' : 4 < j := by
    have u := q.cap
    by_contra! a
    have y := (pushMono 4 (site n-4)).monotone a
    rw [push_at,Nat.add_sub_of_le (by unfold site;omega : 4 ≤ site n)] at y;omega
  rcases (closing_level d n).all t with rfl|⟨rfl,_⟩
  · exact le_antisymm z (minG v)
  omega
end Leaf
end
end R5ZChain
