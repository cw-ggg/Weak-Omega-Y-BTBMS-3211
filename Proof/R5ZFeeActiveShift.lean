import R5ZFeeActivePrefix
/-! 只在原表查第二父。星号片终点以后的非公用发出必可拉回。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (q0 : 2 ≤ q) (g0 : publicRow ≤ g)
include w a b q0 g0

theorem shift_second (l : q < i) (r : i ≤ q+d) (t : q ≤ u) (e : OpenSecond A u i) :
    OpenSecond B (u+d) (i+d) := by
  intro k h T y k0
  rw [every_copy w a b l] at y
  obtain ⟨c,U,k1,eq,rest⟩ := List.map_eq_cons_iff.mp y
  have first : c = entry u ground := (moved_strict q d).injective (eq.trans (by
    simp only [moved,entry,ofLex_toLex,ground_map (show 0 < q by omega),push_right t]))
  obtain ⟨p,V,k2,v,_⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨⟨j,H⟩,rfl⟩ := toLex.surjective p
  have y0 : μ j = k := congrArg (fun z => (ofLex z).1) v
  have eq0 : records A i = entry u ground :: entry j H :: V := by rw [k1,k2,first];rfl
  have j0 : 2 ≤ j := by
    by_contra! j1
    rw [push_left (j1.trans_le q0)] at y0;omega
  have pub : publicAt A j := j0.eq_or_lt.elim (fun e => .inl e.symm) (fun t => .inr (e eq0 t))
  have z := (public_name w q0 (fun _ => g0) ((Table.lt (pair eq0).1).le.trans r)).mpr pub
  rw [y0] at z; exact z.resolve_left (by omega)

omit g0 in
theorem later_site (o : A.Ordered) (l : q < f) (c : Copy B (f+d) m h u v) :
    ∃ r x y, m = μ r ∧ u = x+d ∧ v = y+d ∧ Site A r x y ∧ q < x := by
  have f0 : f ≤ q+d := by have := Table.bound c.source.last.paid.1;omega
  have y := principal_iff.mpr c.source
  rw [principal_copy w a b l f0] at y
  obtain ⟨⟨r,H⟩,pr,j⟩ := Option.map_eq_some_iff.mp y
  change (μ r,H.map μ) = (m,h) at j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
  have t := (test_copy w a b (by omega) l.le r H).mp c.strict
  have z := c.index
  rw [(raw_shift w a b o (by omega) l.le t).1] at z
  obtain ⟨⟨x,y'⟩,p,h⟩ := List.mem_map.mp z
  have u0 : Copy A f r H x y' := ⟨principal_iff.mp pr,t,p⟩
  exact ⟨r,x,y',rfl,(Prod.mk.inj h).1.symm,(Prod.mk.inj h).2.symm,u0.site,l.trans (u0.first o)⟩

omit a q0 g0 in
theorem after_root (l : q+d < i) (k : i < B.n) : B.BelowCol (q+d) i := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ i by omega)
  exact w.site (by omega) (by omega)

omit a q0 g0 in
theorem late_issuer (s : Anchors B) (z : B publicRow 2 (q+d)) (l : q+d < i)
    (c : Copy B f m h u v) (t : Direct B u i) (y : ¬ publicAt B m) : q+d < f := by
  have e := ((mirror_iff c.source).mp (c.range w.ord).starts).choose_spec.1
  have r := t.2 (after_root w b l (Table.bound t.1.choose_spec))
  rcases r.eq_or_lt with rfl|r
  · exact (y (public_in_path (s.supplied w.ord z e.endAt.paid.1
      (s.positive w.ord e.endAt.paid.1 e.positive).1).2)).elim
  have h0 := e.direct.2 (after_root w b r (Table.bound e.lowChild.bit))
  exact h0.lt_of_ne (fun k => y (public_in_path (s.supplied w.ord (k ▸ z) c.source.last.paid.1
    (s.positive w.ord c.source.last.paid.1 c.source.positive).1).2))

theorem window_inactive (o : A.Ordered) (s : Anchors B) (z : B publicRow 2 (q+d))
    (e : Inactive A) : Inactive B := by
  intro m u v i p y t l
  rcases lt_trichotomy i (q+d) with r|rfl|r
  · exact prefix_second w.same (by omega) (by omega) o w.ord e r p y t
  · exact public_second s w.ord z
  obtain ⟨f,h,c⟩ := p
  have r0 := late_issuer w b s z r c t y
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ f by omega)
  obtain ⟨m',x,y',rfl,rfl,rfl,p0,j0⟩ := later_site w a b q0 o (by omega : q < j) c
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ i by omega)
  have k0 : k ≤ q+d := by have := Table.bound t.1.choose_spec;omega
  have d0 := FeeStar.direct w.slide (Nat.lt_succ_iff.mpr k0) (by omega : q < k) x
  rw [push_right j0.le] at d0
  have t0 := d0.mp t
  have m0 : m' < k := lt_of_not_ge fun h => by
    have v' := c.source.direct.1.left
    change μ m' < j+d at v'
    rw [push_right (by omega : q ≤ m')] at v'
    have := c.first w.ord
    have := t.1.left
    omega
  have y0 := mt (public_name w q0 (fun _ => g0) (m0.le.trans k0)).mpr y
  exact shift_second w a b q0 g0 (by omega) k0 j0.le (e p0 y0 t0 (by omega))
end
end R5Z.Fee.Pieces.Forest.Active
