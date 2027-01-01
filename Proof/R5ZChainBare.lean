import R5ZChainEleven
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

theorem zero_late (n : ℕ) (i : ℕ) (_ : i ≤ atZ n) (l : i = 2 ∨ i = 3 ∨ 6 ≤ i) :
    ∀ h, ¬ array n h (i-1) (atZ n) := by
  intro h p
  change col (array n) (atZ n) _ _ at p;rw [same5] at p
  have e : Same (array n) (T 0) 8 := ((extendsZ n).restrict (by unfold atZ;omega)).trans
    (((cover_prefix 0 n).restrict (by omega)).trans (R5Series.term_pre _ _))
  have u := (e (by decide : 5 < 8)).mp p
  have := Table.lt u
  have g := (narrow_root (by decide : 4 ≤ 5) (show i-1 < 4 by omega) u).2
  omega

theorem last_failure (p : Over A x 1 (x+1)) (l : 0 < x)
    (w : col A (x+1) = clip A x .sky G) (b : col A (x+2) = clip A (x+1) .sky G)
    (e : A G x (x+1)) : False := by
  obtain ⟨B,t,y,z⟩ := p.failed
  have q := t.carry (Nat.lt_succ_self _) e
  rw [push_at,push_right (Nat.le_succ x),map_left (Table.valid e) l] at q
  apply z.not_ge
  change Dom (col A (x+2)) (col B (x+2)) (x+2);rw [b]
  rintro i a _ (⟨r,_⟩|⟨rfl,k,f⟩) no
  · exfalso;apply no
    rcases (Nat.le_of_lt_succ (Table.lt r)).eq_or_lt with rfl|h
    · change col A _ _ _ at r;rw [w,clip_at] at r
      rw [le_antisymm r.2 (Gmin r.1)]
      exact Table.trans ((y (Nat.lt_succ_self _)).mpr e) q
    exact (t.late (Nat.lt_succ_self _) (Nat.le_succ x) h).mpr r
  exact (no (Table.lower q ((y.loc (Nat.lt_succ_self _)).mpr k) f)).elim

theorem standard (n : ℕ) : Generated (eleven n) := by
  apply (return_iff _).mp
  change (array n).Regular
  intro r k j v
  have b := v.bound_end;rw [array,code_n,size] at b
  have w := v.width;have l := v.start
  have big : 6 ≤ atZ n := by unfold atZ;omega
  rcases lt_or_ge (j+k) (atZ n+1) with u|u
  · exact (return_iff _).mpr (bridgeNode 0 n).property
      (v.change ((extendsZ n).symm.restrict (by omega)))
  have p : Pattern (array n) (atZ n) := pattern (extendsZ n)
  obtain ⟨a,c⟩ := layers n
  rcases le_or_gt (r+k) (atZ n) with y|y
  · apply no_prior p _ (zero_late n) v y u (by omega) (.inl ⟨rfl,big⟩)
    intro h g;change col (array n) _ _ _ at g;rw [a,clip_at] at g;exact g.2
  have z : r+k = atZ n+1 := by omega
  rcases lt_or_ge r (atZ n) with o|o
  · apply no_prior p (x:=atZ n+1) _ _ v z.le (by omega) (by omega) (.inr z)
    · intro h g;change col (array n) _ _ _ at g;rw [c,clip_at] at g;exact g.2
    intro i f h g t;change col (array n) _ _ _ at t
    rw [a,clip_old (by omega : i-1 < atZ n)] at t
    exact zero_late n i f h g t.1
  obtain rfl : k = 1 := by omega
  obtain rfl : r = atZ n := by omega
  obtain rfl : j = atZ n+1 := by omega
  apply last_failure v (by omega) a c
  change col (array n) _ _ _;rw [a,clip_at]
  have e : Same (array n) (T 0) 8 := ((extendsZ n).restrict (by unfold atZ;omega)).trans
    (((cover_prefix 0 n).restrict (by omega)).trans (R5Series.term_pre _ _))
  have y : array n G 0 (atZ n) := by
    change col (array n) _ _ _;rw [same5,e.colEq (by decide : 5 < 8)]
    exact Table.trans (base 0).bit (fifth 0).edge (GL.trans (LH _)).le
  exact ⟨dest y,le_rfl⟩
end Small
end
end R5ZChain
