import R5ZFrontRetreatSupply

/-! §§10.4–7. Locate a single mismatching column before either subtree exits. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open R5Z R5Z.OY R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
open R5ZFrontYReturn (Live Bound)
variable {A : Table} {q d x j : ℕ} {g : Addr} {σ : Atlas}

/-- Here one need not assume that the failure was selected first. -/
theorem locate (o : A.Ordered) (p : Live A q d g) (bad : ¬ Bound A q d) :
    ∃ j, j ≤ q+d ∧ A.BelowCol q j ∧ A.BelowCol (q+d) (j+d) ∧ A.Over q d j := by
  have b : A.BelowCol q (q+d) := ⟨_,p.top.bit⟩
  have l := b.left
  have k := Table.bound p.top.bit
  have u := block o (l.trans k)
  have v := block o k
  have i := ((u.span _).mp b).2
  have m := u.bound
  have n := v.bound
  rw [Bound,not_le,physical,physical,←rows_take u.nonempty u.bound,←rows_take v.nonempty v.bound,
    moveWord,List.map_take] at bad
  change ((Outer.forecast A q d).take _).take d < _ at bad
  rw [List.lt_iff_exists] at bad
  rcases bad with ⟨_,t⟩|⟨a,h,r,w,t⟩
  · simp only [List.length_take,after_len,forecast_len] at t;omega
  have h0 := h
  have r0 := r
  simp only [List.length_take,after_len,forecast_len] at h0 r0
  refine ⟨q+1+a,by omega,(u.span _).mpr (by omega),(v.span _).mpr (by omega),
    (over_iff o p.last.eq.symm (by omega)).mpr ⟨by omega,by omega,?_,?_⟩⟩
  · intro y e f
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le e
    have eq := w b (by omega)
    rw [List.getElem_take,List.getElem_take,List.getElem_take,List.getElem_take,expected,Outer.actual] at eq
    exact eq.symm
  rw [List.getElem_take,List.getElem_take,List.getElem_take,List.getElem_take,expected,Outer.actual] at t
  exact t

/-- Check an actual attachment only when the two root-internal columns first
    differ. A falling first slot may also discharge the check directly. -/
def LocalRows (A : Table) (q d : ℕ) := ∀ ⦃x⦄, q < x → x ≤ q+d →
  A.BelowCol (q+d) (x+d) → A.Slide A q d x → records A (x+d) ≠ (records A x).map (moved q d) →
    Lower A q d x ∨ ∃ σ, (A publicRow 2 (x+d) ∨ EndPrice σ A (x+d)) ∧ Supply σ A q d x

theorem paid_bound (s : Anchors A) (o : A.Ordered) (ord : TreeOrder A) (p : Live A q d g)
    (rows : LocalRows A q d) : Bound A q d := by
  by_contra bad
  obtain ⟨j,l,b,v,h⟩ := locate o p bad
  have z := ((over_iff o p.last.eq.symm h.width).mp h).2.2.2
  rcases rows h.start l v h.prior z.ne' with y|⟨_,a,u⟩
  · exact y.strict.not_gt z
  exact clash b (a.elim (public_end s o ord) id) u h

end R5ZFrontRetreat
