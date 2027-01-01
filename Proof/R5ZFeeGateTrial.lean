import R5ZFeeGatePrefix
/-! 星号试片的非直接末树。若移后的本组未满，未增一表只到组底，加一恰在末尾多一棵空副列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2750000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table Outer
noncomputable section
variable {A B : Table} {q d i j f t : ℕ} {g h H P R : Addr}

theorem virtual_smaller {p : A.Peak (q+d) R q} (v : Virtual p B) :
    records B (q+d) < records A (q+d) := by
  rw [← records_before v.start.symm (Nat.lt_succ_self _)]
  apply record_lt p.down_same
  have e : col p.down (q+d) = Peak.dec A (q+d) R q := column_eq fun _ _ => put_last p.fits
  rw [e];exact p.decrease p.left

structure ExtraCopy (A B : Table) (q d i : ℕ) (h : Addr) : Prop where
  raised : Issuer A i q h
  old : Issuer B i q h
  strict : after A i < limit i q h
  prior : after B i < limit i q h
  stop : rawStop B i q h = q+d
  cut : rawStop A i q h = q+d+1
  copies : rawRanges A i q h = rawRanges B i q h ++ [(q+d,q+d+1)]
  base : ∀ ⦃g j⦄, q ≤ j → B g j (q+d) → g ≤ low h q

theorem Window.extra_copy (w : Window A B q d (P.tip q t)) {p : A.Peak (q+d) R q} (v : Virtual p B)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (s : Anchors A) (o : A.Ordered) (k : Local A q)
    (pub : publicAt A q) (fee : publicRow ≤ P.tip q t) (scope : Scope B q i (q+d)) (l : i < q+d)
    (u : main B i (P.tip q 0) = some H) (n : ¬ Continued B i H) (z : ¬ pricePlus B (i+d)) :
    ExtraCopy A B q d i H := by
  have x : Issuer B i q H := terminal_issuer scope.1 u n
  have r := issuer_before w.same.symm l x
  have m : low H q = P.tip q 0 := (main_some.mp u).1.2.2
  have q0 := scope.1.1.left
  have q2 : 2 ≤ q := pub.elim (fun e => e.ge) (fun e => (Table.lt e).le)
  have f := s.active o pub r.last.paid.1 (s.positive o r.last.paid.1 r.positive).1
  have g0 : A ground 0 i := Table.trans s.first.bit (Table.trans s.second.bit f public_lt.le) first_lt.le
  obtain ⟨_,c⟩ := (still_of_virtual v) q0 (scope.2.resolve_left l.ne)
  have y := Table.lower c (Loc.of_bit g0) (ground_le (Table.valid c))
  have b0 : P.tip q t < R := by
    obtain ⟨_,j,d0⟩ := w.raised
    rw [(j.unique p).1] at d0;exact d0
  have g1 : low H q < R := by
    rw [m]
    rcases Nat.eq_zero_or_pos t with rfl|t0
    · exact b0
    exact (Addr.tip_right _ _ t0).trans b0
  have y0 := r.last.high (prior_bit o r.direct l p.bit)
  have j0 := (base_interval r.last.paid.1 r.positive p.bit g1 y0).2.2.1
  have c0 := Table.lower p.bit (Table.loc (raised_spec r.last.paid.1 r.positive).1) j0
  have n0 := mt (pricePlus_copy w a b s o q2 fee q0 l.le).mpr z
  obtain ⟨atA,last,h0,V,eq⟩ := terminal_copy s o k q0.le r y c0 n0 a
  obtain ⟨atB,be,stop⟩ := terminal_prefix o w.ord w.same p.bound (Table.bound w.top.bit)
    (virtual_smaller v) l atA last h0 eq
  refine ⟨r,x,atA,atB,stop,last,by rw [be];exact eq,?_⟩
  intro g j b1 b2
  rcases b1.eq_or_lt with rfl|e
  · have bit := (p.right_iff le_rfl).mp ((v.start (Nat.lt_succ_self _)).mp b2)
    have t0 : R ≤ raisedOne q H := ((has (A:=A) (x:=q+d) (Outer.entry q (raisedOne q H))).mp (by rw [h0];simp [mirror])).top p.bit
    exact le_of_not_gt fun l0 => bit.2.not_ge (le_trans t0
      (base_interval r.last.paid.1 r.positive bit.1 l0 (bit.2.le.trans y0)).2.2.1)
  have bit := (p.far_iff e).mp ((v.start (Nat.lt_succ_self _)).mp b2)
  have r0 := ((mirror_iff r).mp h0).choose_spec.1
  exact le_trans (le_of_not_gt fun b => e.not_ge (r.at_low r0.direct r0.lowChild bit b))
    (ground_le (Table.valid (owner_low r.last.paid.1 r.positive).1))
end
end R5Z.Failure.FeeStar
