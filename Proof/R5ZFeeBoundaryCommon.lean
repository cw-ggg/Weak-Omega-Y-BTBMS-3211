import R5ZFeeBoundaryBook
/-! 跨界原价只核真正达到本父次行的旧地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j q d n y L : ℕ} {h g H : Addr}

theorem trial_common (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (z : publicAt A m) (h : Site A m u v) (l : v ≤ q+d) (e : records B (q+d) ≤ records A (q+d)) :
    Carries A ((left q d).parts A) ((right q d).parts B) m u v 0 := by
  intro i r b
  have p := marked s o c h z
  cases t : absName A m v i with
  | none =>
    change weak B u i v = weak A u i v
    rw [weak,weak,common_rows w.same l]
  | some n =>
    obtain ⟨j,a,k⟩ := find_root o p.block r.1.left b
    have f := (p.stem r k a t).common w.same o w.ord (Table.bound w.top.bit) e (a.trans l)
    exact ⟨congrArg (fun t => (ofLex t).1) f,congrArg (fun t => (ofLex t).2) f⟩
variable (w : Window A B q d g) (o : A.Ordered) (s : Anchors A) (c : Returns A)
    (r : Anchors B) (k : Returns B) (e : records B (q+d) ≤ records A (q+d))
include w o s c

theorem cut (p : Issuer A f m h) (t : after A f < limit f m h) (l : f ≤ q)
    (b : A secondRow m q) (fee : publicRow ≤ g) : rawStop A f m h ≤ q := by
  obtain ⟨_,a,v⟩ := w.raised
  have y := at_next o a.bit
  have high := first_lt.trans ((public_lt.trans_le fee).trans v)
  have n := l.lt_of_ne (by rintro rfl;exact test_end y high m h t)
  by_contra! u
  obtain ⟨i,j,z,u0,u1⟩ := (raw_ranges o t).inside n u
  have site := c.place s o (show Site A m i j from ⟨f,h,p,t,z⟩)
  rcases u0.eq_or_lt with rfl|u0
  · exact high.not_ge (site.weak (Nat.lt_succ_self _) ((site.block.span _).mp ⟨_,y⟩).2
      site.before.le le_rfl y)
  exact first_lt.not_ge (site.weak u0 u1 le_rfl site.before.le b)
include r k e
local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B

theorem shared (z : publicAt A m) (a : Site A m u v) (b : Site B m u v) (l : v ≤ q+d) :
    readBundle B (priceStop B) E m (u,v) = readBundle A (priceStop A) D m (u,v) := by
  rw [Atlas.fill,Atlas.fill,read_scan (c.place s o a),read_scan (k.place r w.ord b)]
  exact common_scan w.same (c.place s o a) l (Nat.lt_succ_self _) (trial_common w o s c z a l e)

theorem prior (p : Issuer A f m h) (t : after A f < limit f m h) (l : f ≤ q)
    (z : publicAt A m) (b : A secondRow m q) (fee : publicRow ≤ g) :
    readBundles B (priceStop B) E f m h = readBundles A (priceStop A) D f m h := by
  have u := cut w o s c p t l b fee
  have b0 := (early_test w o fee l m h).1.mpr t
  have p0 := issuer_before w.same (l.trans_lt w.last.earlier) p
  have R := raw_ranges o t
  have eq := (raw_ranges w.ord b0).unique (R.same w.same w.ord (Table.bound w.top.bit)
    (u.trans_lt w.last.earlier))
  rw [readBundles,readBundles,eq.1]
  apply List.map_congr_left
  rintro ⟨i,j⟩ a
  have y := (R.range a).2.trans u
  exact shared w o s c r k e z ⟨f,h,p,t,a⟩ ⟨f,h,p0,b0,by rw [eq.1];exact a⟩
    (y.trans w.last.earlier.le)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
