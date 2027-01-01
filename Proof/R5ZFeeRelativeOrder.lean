import R5ZFeeRelativeSite
/-! §7.1 公用父上各片内外的降序，不用非公用区域的查名条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

variable (s : Anchors A) (o : A.Ordered) (c : Returns A) (σ : Atlas)
include s o c

theorem compare_ranges (l : Site A m u v) (r : Site A m x y) (p : publicAt A m)
    (a : m ≤ q) (b : q ≤ x) (z : u = x+d)
    (t : rows A (u+1) v ≤ run A q d (x+1) y) :
    Keeps (rows A (u+1) v) (run A q d (x+1) y)
      (all A (σ.parts A) m u v) (all A (σ.parts A) m x y) := by
  have L := marked s o c l p
  have R := marked s o c r p
  have q0 := R.base.trans a
  have w : Aligned A (here m u v) (shiftSide m x y q d) :=
    ⟨L,R,le_rfl,q0,.inr a,by simp only [here,shiftSide,push_right b];simp [push,z]⟩
  have j := whole o w (σ.single w) (tails s o σ L R q0 b z) (.inr rfl) (.inl b)
    (by simp only [here,shiftSide,Side.index];omega) (by change run A 2 0 (u+1) v ≤ _; rwa [run_zero])
  simp only [here,shiftSide,Side.raw,run_zero] at j
  exact j

theorem trees (pub : publicAt A m) (p : Site A m u v) : Desc (ofLex (all A (σ.parts A) m u v)).1 := by
  apply scan_desc
  apply (roots_sorted _ _ _ _).imp_of_mem
  intro x i hx hi l k n tk tn
  obtain ⟨x0,x1,X⟩ := roots_mem.mp hx
  obtain ⟨i0,i1,I⟩ := roots_mem.mp hi
  have z := marked s o c p pub
  obtain ⟨y,y1,Y⟩ := find_root o z.block X.1.left x1
  obtain ⟨j,j1,J⟩ := find_root o z.block I.1.left i1
  have e := direct_return o l Y J X I (c.inside p X l I J j1)
  have req : Aligned A (here m u v) (shiftSide m u v x (i-x)) :=
    ⟨z,z,le_rfl,by change 2 ≤ x;have := later_root s o p;omega,.inr (z.before.trans X.1.left).le,
      by simp only [here,shiftSide,push_left X.1.left];simp [push]⟩
  have t : y ≤ i := le_of_not_gt fun a => X.1.left.not_ge (I.2 ((Y.span _).mpr ⟨l,a⟩))
  have cmp := tree_step req (σ.single req) ⟨I,J,j1⟩ ⟨X,Y,y1⟩ (.inr rfl) (.inl le_rfl)
    (by simp only [Side.index,here,shiftSide];omega) tn tk
    (by change run A 2 0 i j ≤ _;rwa [run_zero]) (fun _ _ => t.trans_lt i1)
  exact cmp.elim le_of_lt (fun h => h.1.le)

theorem bundles (pub : publicAt A m) (a : Issuer A f m h) (t : after A f < limit f m h) :
    Bundles (readBundles A (priceStop A) (σ.fill A) f m h) := by
  constructor
  · rw [readBundles,OY.Desc,List.pairwise_map]
    apply (ranges_up _ _).1.imp_of_mem
    rintro ⟨x,y⟩ ⟨u,v⟩ i j l
    have g : Copy A f m h x y := ⟨a,t,i⟩
    have b : Copy A f m h u v := ⟨a,t,j⟩
    apply (bundle_strict (unrank_strict A m)).le_iff_le.mp
    rw [Atlas.fill,read_all (c.place s o b.site),read_all (c.place s o g.site)]
    have w := same_return o l (g.range o) (b.range o) (c.outside g b l)
    have k := compare_ranges s o c σ b.site g.site pub (g.source.direct.1.left.trans (g.first o)).le
      le_rfl (Nat.add_sub_of_le l.le).symm w
    exact k.elim le_of_lt (fun h => h.1.le)
  intro z hz
  obtain ⟨⟨u,v⟩,j,rfl⟩ := List.mem_map.mp hz
  have r : Site A m u v := ⟨f,h,a,t,j⟩
  have T := trees s o c σ pub r
  rw [← read_all (c.place s o r) _ (priceStop A)] at T
  change Desc ((ofLex (readBundle A (priceStop A) (σ.fill A) m (u,v))).1.map
    (rankTree (unrank A m))) at T
  rw [OY.Desc,List.pairwise_map] at T
  exact T.imp (fun y => (rank_tree_strict (unrank_strict A m)).le_iff_le.mp y)
end
end R5Z.Fee.Pieces.Forest.Relative
