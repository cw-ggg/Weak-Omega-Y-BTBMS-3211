import R5ZChainOffset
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
variable {d k : ℕ}

theorem rise (k n : ℕ) (w : Law (panel (k+1) n) W (cap n+1)) :
    W (G,cap n) = H k+1 := by
  obtain ⟨a,v⟩ := bridge_reached (k+1) n (k+1+4) (by omega) (by omega)
  obtain ⟨c,_⟩ := moved (s:=bridgeNode (k+1) n) (k:=k+1) (bridge_eq _ _) v le_rfl
  have f : Same (code a.val) (T (k+1)) 8 := ((((head_eq v).restrict (by omega)).trans
    (cover_prefix _ _)).restrict (by omega)).trans (R5Series.term_pre _ _)
  have y : Anchor (code a.val) 4 := fun ⦃_ _⦄ q => mid _ ((f (by decide : 4 < 8)).mp q)
  have z := (f (by decide : 4 < 8)).mpr (base (k+1)).bit
  have e := align y z (anchor v (by omega))
  have q : col (panel (k+1) n) (site n) = col (T k) 5 := (c.colEq (Nat.lt_succ_self _)).trans e
  have r : Anchor (panel (k+1) n) 4 := fun ⦃_ _⦄ q => y ((c (by unfold site;omega : 4 < site n+1)).mp q)
  have g : panel (k+1) n G 0 (site n) := by
    change col (panel _ _) _ _ _;rw [q];exact Table.trans (base k).bit (fifth k).edge (GL.trans (LH _)).le
  have u : site n < cap n+1 := by unfold site cap;omega
  have l := local_fee (code_order _) w u (mirror_peak _ _) (fun ⦃_ _⦄ => high_end _ _)
    (minG (mirror_peak (k+1) n).bit) (dest g) (Nat.lt_succ_self _)
  rw [payment r q w u (by unfold site;omega) (code_order _)] at l;unfold panel at *;omega

theorem last_step (k n : ℕ) : ∃ v : ℕ,
    (mirror (k+1) n).val.val[cap n-1]? = some v ∧
    (mirror (k+1) n).val.val[cap n]? = some (v+H k+1) := by
  obtain ⟨W,w⟩ := supply (panel (k+1) n) (cap n+1)
  have a := seam_link (k+1) n
  have m : 0 < cap n-1 := by unfold cap;omega
  have b := Table.bound a;rw [panel,code_n] at b
  have r := actual_fee (by omega) b (List.getElem?_eq_getElem b) w (by omega)
  have l : cap n-1 < len (mirror (k+1) n).val := by omega
  have y := actual_fee m l (List.getElem?_eq_getElem l) w (by omega)
  have t := successive w (by omega : cap n-1+1 < cap n+1)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ cap n)];exact a)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ cap n),rise k n w] at t
  refine ⟨_,List.getElem?_eq_getElem l,?_⟩
  rw [List.getElem?_eq_getElem b];congr 1;unfold panel at t;omega
end Leaf
end
end R5ZChain
