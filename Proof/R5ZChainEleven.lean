import R5ZChainSmall
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Small
abbrev atZ (n : ℕ) := 8+n*3+1

def eight (n : ℕ) := snoc (bridgeNode 0 n).val (by rw [cover_len];omega) 7

def eleven (n : ℕ) := snoc (eight n) (by rw [eight,snoc_len,cover_len];omega) 10

abbrev array (n : ℕ) := code (eleven n)

theorem size (n : ℕ) : len (eleven n) = atZ n+3 := by rw [eleven,snoc_len,eight,snoc_len,cover_len]

theorem extendsZ (n : ℕ) : Same (array n) (cover 0 n) (atZ n+1) := by
  have a : len (bridgeNode 0 n).val = atZ n+1 := cover_len _ _
  rw [← a];exact (snoc_pre (s:=eight n) _ 10).restrict (by rw [eight,snoc_len];omega) |>.trans (snoc_pre _ 7)

theorem same5 (n : ℕ) : col (array n) (atZ n) = col (array n) 5 := by
  have e := extendsZ n
  rw [e.colEq (Nat.lt_succ_self _),e.colEq (by unfold atZ;omega : 5 < atZ n+1)]
  exact cover_last _ _

theorem weight5 (w : Law (array n) W (atZ n+3)) : W (G,atZ n) = 3 := by
  have e : Same (array n) (T 0) 8 := ((extendsZ n).restrict (by unfold atZ;omega)).trans
    (((cover_prefix 0 n).restrict (by omega)).trans (R5Series.term_pre _ _))
  have a : W (G,5) = 3 := (fifth 0).weightG (code_order _) (w.same e.symm (by unfold atZ;omega)) (by decide) (by decide)
  rw [← a,w (by omega : atZ n < atZ n+3),w (by unfold atZ;omega : 5 < atZ n+3),same5]

theorem reuse_G (p : Loc A x G) (o : A.Ordered) :
    fee W (clip A x .sky G) = fee W (col A x) + W (G,x) := by
  rw [clip_G o p (Addr.le_sky _),floor_all (fun ⦃_ _⦄ _ => Addr.le_sky _)]

theorem layers (n : ℕ) :
    col (array n) (atZ n+1) = clip (array n) (atZ n) .sky G ∧
    col (array n) (atZ n+2) = clip (array n) (atZ n+1) .sky G := by
  obtain ⟨W,w⟩ := supply (array n) (atZ n+3)
  have o := code_order (eleven n)
  have p : Loc (array n) (atZ n) G := by
    have y := (extendsZ n).loc (h:=G) (Nat.lt_succ_self _)
    exact y.mpr (dest (Table.lower (copy_peak 0 n).bit (dest
      ((cover_prefix 0 n (by omega : 4 < 8+n*3)).mpr
        ((R5Series.term_pre (last_peak 0) _ (by decide : 4 < 8)).mpr (base 0).bit)))
      (GL.trans (LH _)).le))
  have v : (eleven n).val[atZ n+1]? = some 8 ∧ (eleven n).val[atZ n+2]? = some 11 := by
    change (((bridgeNode 0 n).val.val ++ [8]) ++ [11])[atZ n+1]? = _ ∧
      (((bridgeNode 0 n).val.val ++ [8]) ++ [11])[atZ n+2]? = _
    have e : (bridgeNode 0 n).val.val.length = atZ n+1 := cover_len _ _
    rw [List.append_assoc,List.getElem?_append_right (by omega : (bridgeNode 0 n).val.val.length ≤ atZ n+1),List.getElem?_append_right (by omega : (bridgeNode 0 n).val.val.length ≤ atZ n+2),e,
      Nat.sub_self,show atZ n+2-(atZ n+1) = 1 by omega];exact ⟨rfl,rfl⟩
  have a : fee W (col (array n) (atZ n)) + 1 = 5 := by
    rw [same5]
    have e : Same (array n) (tilesAt 0 n) (8+n*3) := ((extendsZ n).restrict
      (by unfold atZ;omega)).trans (cover_prefix 0 n)
    rw [e.colEq (by omega : 5 < 8+n*3)]
    have eq : Same (array n) (T 0) 8 := (e.restrict (by omega)).trans (R5Series.term_pre _ _)
    rw [(R5Series.term_pre (last_peak 0) n).colEq (by decide : 5 < 8)]
    exact actual_fee (by decide) (by change 5 < 9;decide) rfl (w.same eq.symm (by unfold atZ;omega)) (by decide)
  have k := weight5 w
  have t : col (array n) (atZ n+1) = clip (array n) (atZ n) .sky G := by
    apply digit (by omega) (by rw [size];omega) v.1 w (by omega) (clip_ready o p (Addr.le_sky _))
    rw [reuse_G p o];omega
  have e : array n G (atZ n) (atZ n+1) := by
    change col (array n) _ _ _;rw [t,clip_at];exact ⟨p,le_rfl⟩
  have y := successive w (by omega) e
  have z : fee W (col (array n) (atZ n+1)) + 1 = 8 :=
    actual_fee (by omega) (by rw [size];omega) v.1 w (by omega)
  refine ⟨t,?_⟩
  apply digit (by omega) (by rw [size];omega) v.2 w (by omega) (clip_ready o (dest e) (Addr.le_sky _))
  rw [reuse_G (dest e) o];omega
end Small
end
end R5ZChain
