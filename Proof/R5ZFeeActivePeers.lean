import R5ZFeeActiveControl
/-! 两种同胞关系可直接从共同前缀搬运，后树的终点不必相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

inductive Peers (A : Table) (x y : ℕ) : Prop where
  | copies {f m : ℕ} {h : Addr} {u v : ℕ} : Copy A f m h x u → Copy A f m h y v → Peers A x y
  | siblings {m u v : ℕ} : Site A m u v → Direct A u x → Direct A u y → records A x = records A y →
      Peers A x y

theorem Peers.equal (o : A.Ordered) (p : Peers A x y) : records A x = records A y := by
  cases p with
  | copies c d => exact (c.range o).starts.trans (d.range o).starts.symm
  | siblings _ _ _ e => exact e

theorem Peers.prefix (w : A.Same B n) (a : n ≤ A.n) (b : n ≤ B.n) (o : A.Ordered)
    (r : B.Ordered) (l : x < y) (t : y < n) (p : Peers A x y) : Peers B x y := by
  cases p with
  | @copies f m h u v c d =>
    have f0 := c.first o
    have p := issuer_before w (by omega : f < n) c.source
    have z := (strict_prefix w a b (by omega : f+2 < n) m h).mp c.strict
    obtain ⟨_,e⟩ := mirror_site r p z ((records_before w (l.trans t)).symm.trans (c.range o).starts)
    obtain ⟨_,e'⟩ := mirror_site r p z ((records_before w t).symm.trans (d.range o).starts)
    exact .copies e e'
  | @siblings m u v s dx dy e =>
    obtain ⟨f,h,c⟩ := s
    have f0 := c.first o
    have x0 := dx.1.left
    have p := issuer_before w (by omega : f < n) c.source
    have z := (strict_prefix w a b (by have := dx.1.left; omega : f+2 < n) m h).mp c.strict
    obtain ⟨_,d⟩ := mirror_site r p z ((records_before w (dy.1.left.trans t)).symm.trans (c.range o).starts)
    exact .siblings d.site (direct_prefix w (l.trans t) dx) (direct_prefix w t dy)
      ((records_before w (l.trans t)).symm.trans (e.trans (records_before w t)))

theorem Peers.clear (o : A.Ordered) (c : Returns A) (l : 0 < L) (p : Peers A x (x+L))
    (u : A.BelowCol (x+L) X) : Until A x L X := by
  have t : x < x+L := by omega
  have a : ∃ v, Clear A x (x+L) v ∧ X < v := by
    cases p with
    | copies a b => exact ⟨_,c.outside a b t,(((b.range o).span _).mp u).2⟩
    | siblings s dx dy e =>
      obtain ⟨_,_,h⟩ := s
      have k := h.range o
      obtain ⟨v,b,z⟩ := find_root o k dy.1.left (((k.span _).mp dy.1).2)
      exact ⟨_,c.inside h.site dx t dy z b e,((z.span _).mp u).2⟩
  obtain ⟨_,h,r⟩ := a
  rw [Clear,Nat.add_sub_cancel_left] at h
  exact fun i b => h i (b.trans_lt r)

theorem to_returns (r : A.Ordered) (f : ∀ ⦃x L k⦄, Peers A x (x+L) →
    A.BelowCol (x+L) (k+L) → ¬ A.Over x L k) : Returns A := by
  constructor
  · intro a m h x u y v c d l i j t
    have e := Nat.add_sub_of_le l.le
    apply f _ _ t
    · rw [e];exact .copies c d
    rw [e]; exact ((d.range r).span _).mpr ⟨by have := t.start;omega,j⟩
  intro m u v x y z s dx l dy w _ h i j t
  have e := Nat.add_sub_of_le l.le
  apply f _ _ t
  · rw [e];exact .siblings s dx dy h
  rw [e];exact (w.span _).mpr ⟨by have := t.start;omega,j⟩
end
end R5Z.Fee.Pieces.Forest.Active
