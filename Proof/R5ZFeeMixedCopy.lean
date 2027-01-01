import R5ZFeeMixedView
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

def rise (A B : Table) (q d : ℕ) := depth B (q+d) - depth A q

theorem depth_push (w : Window A B q d g) (u : q ≤ i) (k : i ≤ q+d) :
    depth B (i+d) = depth A i + rise A B q d := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases u.eq_or_lt with rfl|u
    · have l := depth_lt (show B.BelowCol q (q+d) from ⟨_,w.top.bit⟩)
      rw [rise,depth_same w.same w.last.earlier];omega
    have b := (below_shift w.slide u (Nat.lt_succ_of_le k)).mp (w.site u k)
    obtain ⟨m,_,y,z⟩ := last_on (show ∃ m, m < i ∧ A.BelowCol m i from ⟨q,u,b⟩)
    have a : Direct A m i := ⟨y,fun ⦃_⦄ v => z _ v.left v⟩
    have p := (FeeStar.direct w.slide (Nat.lt_succ_of_le k) u m).mpr a
    rw [push_right (a.2 b)] at p
    rw [depth_succ p,depth_succ a,ih m y.left (a.2 b) (y.left.le.trans k)];omega

variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
  (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g) (z : publicAt A q)
include w a b s o p e z

theorem clear_push (l : q < i) (k : i ≤ q+d) : clear B (q+d) (i+d) ↔ clear A q i := by
  have y {f : ℕ} := priceStop_copy (f:=f) w a b s o p e z
  constructor
  · intro h f t u v
    have r := (FeeStar.below w.slide (Nat.lt_succ_of_le k) l f).mpr v
    rw [push_right t] at r
    have x := h (f+d) (by omega) (by omega) r
    rw [y t (u.le.trans k)] at x;omega
  intro h f t u v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ f by omega)
  have l0 : q ≤ j := by omega
  have v' := FeeStar.below w.slide (Nat.lt_succ_of_le k) l j
  rw [push_right l0] at v'
  rw [y l0 (by omega)]
  exact Nat.add_le_add_right (h j l0 (by omega) (v'.mp v)) _

theorem sites_push : seen B (q+d) = (seen A q).map (· +d) := by
  have t (C : Table) (r : ℕ) : (seen C r).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  apply (t _ _).eq_of_mem_iff ((t A q).map (· +d) (fun _ _ h => Nat.add_lt_add_right h d))
  intro j
  rw [mem_seen,List.mem_map]
  have y (i : ℕ) (l : q < i) (k : i ≤ q+d) : shown B (q+d) (i+d) ↔ shown A q i := by
    rw [shown,shown,←below_shift w.slide l (Nat.lt_succ_of_le k),public_copy w p (fun _ => e) l k,
      clear_push w a b s o p e z l k,hidden,hidden,(natural_hidden w a b s o p e z l k).2]
  constructor
  · intro v
    have t := v.1.left
    have n := Table.bound v.1.choose_spec
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    exact ⟨i,mem_seen.mpr ((y i (by omega) (by omega)).mp v),rfl⟩
  rintro ⟨i,h,rfl⟩
  have v := mem_seen.mp h
  have n := Table.bound v.1.choose_spec
  exact (y _ v.1.left (by omega)).mpr v

omit w a b s o p e z in
theorem head_push (r : PublicTrial A B q d) (u : shown A q i) :
    publicHead (fees (right q d) B) B (priceStop B) (i+d) =
      headMove (positionOf A q) (gapWidth A B q d i)
        (publicHead (fees (left q d) A) A (priceStop A) i) := by
  have t := r.allHeads
  rw [r.positions,List.map_map] at t
  exact List.map_inj_left.mp t i (List.mem_filter.mpr ⟨mem_sites.mpr ⟨Table.bound u.1.choose_spec,u.1⟩,
    decide_eq_true ⟨u.2.1,u.2.2.1⟩⟩)

def delta (n m d : ℕ) : Leaf → Leaf := pair (· +n) (headMove m d)

def image (σ : Atlas) (A B : Table) (q d : ℕ) : Body := toLex
  ((seen A q).map (fun i => delta (rise A B q d) (positionOf A q) (gapWidth A B q d i) (leaf σ A i)),
   endFee σ A q)

theorem copy_view (r : PublicTrial A B q d) :
    view (right q d) B (q+d) = image (left q d) A B q d := by
  obtain ⟨_,k,_⟩ := w.raised
  have f := w.site w.last.earlier le_rfl
  rw [view,image,end_min w.ord f b,end_min o (show A.BelowCol q (q+d) from ⟨_,k.bit⟩) a,
    sites_push w a b s o p e z,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i h
  have t := mem_seen.mp h
  have y := Table.bound t.1.choose_spec
  simp only [Function.comp_apply,leaf,delta,pair,ofLex_toLex,depth_push w t.1.left.le (by omega : i ≤ q+d),
    head_push r t]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
