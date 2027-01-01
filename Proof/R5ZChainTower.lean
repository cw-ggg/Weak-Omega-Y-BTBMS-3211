import R5ZChainRoot
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

structure Stem (A : Table) (x k : ℕ) : Prop where
  root : Anchor A x
  link : x ≠ 0 → A G 0 x
  form : col A (x+1) = clip A x (bare x k) (bare x k)

namespace Stem
variable {k d e : ℕ} (s : Stem A x k)
include s

theorem edge : A (bare x k) x (x+1) := by
  change col A _ _ _;rw [s.form,clip_at];exact ⟨Loc.head _ _ _,le_rfl⟩

theorem bound (p : A h i (x+1)) : h ≤ bare x k := by
  change col A _ _ _ at p;rw [s.form] at p
  exact p.elim And.right (fun z => z.2.2)

theorem slots (p : A h i (x+1)) : (h = G ∧ x ≠ 0) ∨ ∃ d, d ≤ k ∧ h = bare x d ∧ i = x := by
  have y := s.bound p
  change col A _ _ _ at p;rw [s.form] at p
  rcases p with ⟨a,_⟩|⟨rfl,b,_⟩
  · exact .inl ⟨(s.root a).1,ne_of_gt ((Nat.zero_le _).trans_lt (Table.lt a))⟩
  rcases s.root.local_cases b with ⟨u,rfl⟩|⟨d,rfl⟩
  · exact .inl ⟨rfl,(Table.lt u).ne'⟩
  exact .inr ⟨_,(bare_mono _).le_iff_le.mp y,rfl,rfl⟩

theorem weight (o : A.Ordered) (w : Law A W n) (l : x+1 < n) (y : d ≤ k) :
    W (bare x d,x+1) + d = k+1 := by
  have a := split_fee w l (bare x d)
  rw [floor_clip o (show Loc A x (bare x d) from Loc.head _ _ _) ((bare_mono _).monotone y) s.form,
    s.form,s.root.single s.link o w (by omega),s.root.single s.link o w (by omega)] at a;omega

abbrev limb (x d e : ℕ) := (bare x d).tip (x+1) e

theorem branchWeight (o : A.Ordered) (w : Law A W n) (l : x+1 < n) (y : d+1 ≤ k) (e : ℕ) :
    W (limb x (d+1) e,x+1) + d = k+1 := by
  have a : (pieces (col A (x+1))).filter (fun p => limb x (d+1) e < p.1) =
      (pieces (col A (x+1))).filter (fun p => bare x d < p.1) := by
    ext ⟨h,i⟩;rw [Finset.mem_filter,Finset.mem_filter,pieces_iff (A.fits _)]
    apply and_congr_right;intro p
    have g : bare x d < limb x (d+1) e := Addr.lt_tip (Loc.head _ _ A).valid (by simp)
      (bare_mono x (Nat.lt_succ_self d)) _
    refine ⟨g.trans,fun z => ?_⟩
    rcases s.slots p with ⟨rfl,u⟩|⟨r,_,rfl,_⟩
    · exact ((s.root.lt (s.link u) d).asymm z).elim
    exact (Addr.tip_lt _ _ _).trans_le ((bare_mono x).monotone ((bare_mono x).lt_iff_lt.mp z))
  have b := s.weight o w l (show d ≤ k by omega)
  rw [w l] at b;rw [w l,a];exact b

theorem locG (u : x ≠ 0) : Loc A (x+1) G :=
  dest (Table.trans (s.link u) s.edge (s.root.lt (s.link u) k).le)

theorem weightG (o : A.Ordered) (w : Law A W n) (l : x+1 < n) (u : x ≠ 0) :
    W (G,x+1) = k+2 := by
  have a := split_fee w l G
  rw [floor_clip o (dest (s.link u)) (s.root.lt (s.link u) k).le s.form,
    clip_G o (dest (s.link u)) le_rfl,split_fee w (by omega),s.form,
    s.root.single s.link o w (by omega),shell,if_neg u] at a
  omega
end Stem
end
end R5ZChain
