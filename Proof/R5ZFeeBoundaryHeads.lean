import R5ZFeeBoundarySafe
/-! 公用试写的逐格、直接孩子及全部可见头移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u x i j q d n y L : ℕ} {h g H : Addr}

local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B
local notation "K" => spliceCost A B q d
local notation "J" => cost (right q d) B
variable (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (r : Anchors B) (k : Returns B) (e : publicRow ≤ g) (a : A.n = q+d+1)
    (sm : records B (q+d) ≤ records A (q+d))
include w o s c r k e a sm
local notation "U" => fees (left q d) A
local notation "V" => fees (right q d) B

theorem public_result (p : 2 ≤ q) (t : HeadTrial A B q d (priceBook A K) (priceBook B J)
    (priceStop A) (priceStop B)) : PublicTrial A B q d := by
  have b := usable w o s c r k e a sm
  have lft (x) (y : q < x) (z : A publicRow 2 x) (h) :
      published U A (priceStop A) h x = published (priceBook A K) A (priceStop A) h x :=
    (equal_public s o b y z _ _).symm
  have rgt (x) (y : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) (h) :
      published V B (priceStop B) h (x+d) = published (priceBook B J) B (priceStop B) h (x+d) :=
    (Relative.equal_public r w.ord (actual_cost (q:=q) (d:=d)) ((public_copy w p (fun _ => e) y l).mpr z) _ _).symm
  have moved (x) (hx : x ∈ publicSites U A q (priceStop A)) : publicHead V B (priceStop B) (x+d) =
      headMove (positionOf A q) (gapWidth A B q d x) (publicHead U A (priceStop A) x) := by
    obtain ⟨y,z⟩ := List.mem_filter.mp hx
    obtain ⟨t0,u0⟩ := mem_sites.mp y
    have u := u0.left
    have l : x ≤ q+d := by omega
    have pub := (of_decide_eq_true z).1
    rw [publicHead,publicHead,rankedFees,rankedFees,lft _ u pub,rgt _ u l pub]
    exact t.fees.heads u l pub
  refine ⟨t.fees.physical.positions,?_,?_,?_,?_⟩
  · intro x u l z h
    rw [lft _ u z,rgt _ u l z]
    exact t.fees.physical.all.single u l h
  · intro x u l z
    rw [rankedFees,rankedFees,lft _ u z,rgt _ u l z]
    exact (t.fees.byRank u l z).2.2.2
  · have eq : directSites V B (q+d) (priceStop B) = (directSites U A q (priceStop A)).map (· + d) := t.sites
    rw [directHeads,directHeads,eq,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨y,z⟩ := List.mem_filter.mp hx
    obtain ⟨j,l⟩ := mem_sites.mp (List.mem_filter.mp y).1
    obtain ⟨g,m,n⟩ := w.over (of_decide_eq_true z) (by omega)
    have name := (s.supplied o (of_decide_eq_true (List.mem_filter.mp y).2).1 m
      (public_lt.trans (e.trans_lt n))).2
    have h := moved x y
    rw [gapWidth,if_pos name] at h
    exact h
  have eq : publicSites V B (q+d) (priceStop B) = (publicSites U A q (priceStop A)).map (· + d) :=
    t.fees.physical.positions
  rw [eq,List.map_map]
  exact List.map_congr_left moved
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
