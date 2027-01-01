import R5ZFeeGatePaid
/-! 原词首败以前，试写根以前各副列的第一后裔仍只取一裸。试写根自己不是这种副列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {q d j x i u v m f y : ℕ} {g h : Addr}

theorem signal_until (o : A.Ordered) (k : First A q d j) (b : x ≤ y) (z : y ≤ q)
    (r : records A x = records A y) (c : m < x) (t : records A (x+1) < signal x m) :
    records A (y+1) < signal y m := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le b
  rcases Nat.eq_zero_or_pos D with rfl|d0
  · exact t
  have p : A.Return x (x+D) := by intro h i _;rw [record_same r]
  have e : (signal x m).map (moved x D) = signal (x+D) m := by
    have g : ground.map (push x D) = ground := ground_map (by omega)
    simp only [signal,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,push_left c,push_at,g]
  have l := k.over.start
  have a := k.over.width
  have n := k.over.bound_end
  refine lt_of_le_of_lt ?_ ((map_strict (moved_strict x D) t).trans_eq e)
  by_contra! u
  rw [Nat.add_right_comm x D 1] at u
  have bad := (over_iff o p d0).mpr ⟨Nat.lt_succ_self x,by omega,fun _ h t => by omega,u⟩
  have := k.time bad;omega

variable (w : Window A B q d g) (o : A.Ordered) (k : First C q d j)
    (c : C.Same A (q+d)) (r : C.Ordered) (z : C g q (q+d)) (e : publicRow ≤ g)
include w o k c r z e

theorem early_signal (p : Issuer A f m h) (t : after A f < limit f m h)
    (l : u ≤ q) (a : records A u = mirror f m h) : u < q ∧ records A (u+1) < signal u m := by
  have b := ((mirror_iff p).mp a).choose_spec.1
  have n := b.direct.1.left
  have y := w.last.earlier
  obtain ⟨_,v,s⟩ := w.raised
  have lt := first_lt.trans (public_lt.trans_le e)
  have hi : f+1 < q := by
    apply (show f+1 ≤ q by omega).lt_of_ne
    intro h0
    subst q
    have d := (test_prev (at_next o v.bit) (lt.trans s) m h).mp t
    have h1 : f+1 = u := by omega
    exact d.ne (by rw [h1,a])
  have l1 : f+2 < q+d := by omega
  have b0 := (test_two (l1.trans_le (by have := v.bound;omega)) m h).mp t
  have u0 : records A (f+1) = mirror f m h := by
    rcases (show f+1 ≤ u from n).eq_or_lt with l|l
    · rw [l,a]
    have v0 := record_before o l (fun ⦃_ _⦄ w => Nat.lt_succ_iff.mpr (b.direct.2 ⟨_,w⟩))
    exact (b0.resolve_left (fun e => e.not_ge (a.symm.trans_le v0))).1
  have m0 : records C (f+1) = records C u := by
    rw [records_before c (hi.trans y),records_before c (l.trans_lt y),a,u0]
  have j0 : records C (f+1+1) < signal (f+1) m :=
    (records_before c l1).trans_lt (b0.resolve_left u0.not_lt).2
  have u1 := signal_until r k n l m0 (p.direct.1.left.trans (Nat.lt_succ_self _)) j0
  have l0 := l.lt_of_ne (by
    intro be;subst u
    exact u1.asymm (above_ground (at_next r z) lt _))
  exact ⟨l0,(records_before c (by omega : u+1 < q+d)).symm.trans_lt u1⟩
end
end R5Z.Fee.Pieces
