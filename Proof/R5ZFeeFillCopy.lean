import R5ZFeeFillAt
/-! 从可见位置上的递归内容推导整份副列及主点绝对报价移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d x i u v m f : ℕ} {g h : Addr}
    {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
    (y : Fills A B q d D E) (r : Issuer A f m h) (k : q < f) (t : after A f < limit f m h)
include w a b s o p e pub y r k t

theorem Fills.single (j : (u,v) ∈ rawRanges A f m h) :
    rankBundle (unrank B (μ m)) (readBundle B (priceStop B) E (μ m) (moveRange d (u,v))) =
      rankBundle (μ) (rankBundle (unrank A m) (readBundle A (priceStop A) D m (u,v))) := by
  obtain ⟨_,z,h0⟩ := mirrors_spec t
  have f0 : f ≤ q+d := by have := Table.bound r.last.paid.1;omega
  have m0 := r.direct.2 ((below_shift w.slide k (Nat.lt_succ_of_le f0)).mp (w.site k f0))
  have z0 : RootRange A (mirror f m h) u v := ranges_real o z h0 _ j
  have u0 := k.trans ((mirror_iff r).mp z0.starts).choose_spec.1.direct.1.left
  simp only [readBundle,moveRange,body_sites w a b s o p e pub u0.le z0.bound,List.head?_map]
  cases c : (bodySites A (priceStop A) u v).head? with
  | none => rfl
  | some i =>
    have l := body_first c
    have lt := l.2.trans_le z0.bound
    have v0 := body_ground r z0 l.1 l.2
    apply FilledAt.read (y r k t j c)
    rw [show i+d-1 = i-1+d by omega]
    exact number_moved w s o p e pub m0 (by omega) (by rw [show i-1+1 = i by omega];exact v0) v

theorem Fills.sequence :
    openedBodies B (priceStop B) E (f+d) (μ m) (h.map (μ)) =
      (openedBodies A (priceStop A) D f m h).map (rankBundle (μ)) := by
  rw [openedBodies,openedBodies,readBundles,readBundles,(raw_shift w a b o (by omega) k.le t).1]
  simp only [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ j
  exact y.single w a b s o p e pub r k t j

theorem Fills.quote [LinearOrder β] [OrderBot β] :
    absoluteQuote B (quoteAll B (priceStop B) E) (f+d) (μ m) =
      PacketMap.packet q d (absoluteQuote A (quoteAll A (priceStop A) D) f m) := by
  have f0 : f ≤ q+d := by have := Table.bound r.last.paid.1;omega
  have u : Issuer B (f+d) (μ m) (h.map (μ)) := principal_iff.mp (by
    rw [principal_copy w a b k f0,principal_iff.mpr r];rfl)
  rw [absolute_bodies u,absolute_bodies r,y.sequence w a b s o p e pub r k t,bill_rank,packet_rank]
end
end R5Z.Fee.Pieces
