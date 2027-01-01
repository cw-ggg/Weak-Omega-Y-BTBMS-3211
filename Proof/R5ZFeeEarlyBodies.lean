import R5ZFeeEarlyRange
/-! 只在完整试写根落在一份更早私人材料内部且不取本父次行时，才单独比较跨界内容。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B C : Table} {q d j x i u v m f y : ℕ} {g h : Addr}
  {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}

def CrossingFill (A B : Table) (q : ℕ) (D E : Fill γ β ν) :=
  ∀ ⦃f m h⦄, Issuer A f m h → Inside A f q → after A f < limit f m h → InReplica A q f m h →
    ¬ A secondRow m q → readBundles B (priceStop B) E f m h = readBundles A (priceStop A) D f m h

theorem small_clear (s : Anchors A) (o : A.Ordered) (pub : publicAt A q) (b : q ≤ 5) :
    CrossingFill A B q D E := by
  rintro f m h p _ t ⟨u,v,j,l,_⟩ n
  have r := ((mirror_iff p).mp ((raw_ranges o t).range j).1.starts).choose_spec.1.direct.1.left
  have y := (s.positive o p.last.paid.1 p.positive).2
  have z := p.direct.1.left
  obtain rfl : m = 2 := by omega
  exact (n (Table.lower (pub.resolve_left (by omega)) (Table.dest s.second.bit) public_lt.le)).elim

variable (w : Window A B q d g) (o : A.Ordered) (k : First C q d j)
    (c : C.Same A (q+d)) (r : C.Ordered) (z : C g q (q+d)) (e : publicRow ≤ g)
    (a : SharedFills A q d D E) (x0 : CrossingFill A B q D E)
include w o k c r z e a x0

theorem early_bodies (p : Issuer A f m h) (n : Inside A f q) (t : after A f < limit f m h) :
    readBundles B (priceStop B) E f m h = readBundles A (priceStop A) D f m h := by
  rcases early_range w o k c r z e p t n with l|⟨y,b⟩
  · have f0 := n.elim Eq.le (fun b => b.left.le)
    have r0 := raw_ranges o t
    have e0 := (early_test w o e f0 m h).1.mpr t
    have eq := (raw_ranges w.ord e0).unique (r0.same w.same w.ord (Table.bound w.top.bit)
      (l.trans_lt w.last.earlier))
    rw [readBundles,readBundles,eq.1]
    symm
    apply List.map_congr_left
    rintro ⟨u,v⟩ b
    have y := r0.range b
    have h0 := y.2.trans l
    apply a.before w.same o p t b (h0.trans (Nat.le_add_right _ _))
    exact fun _ => (early_signal w o k c r z e p t (y.1.nonempty.le.trans h0) y.1.starts).2
  exact x0 p n t y b

theorem early_quote [LinearOrder β] [OrderBot β] (p : Issuer A f m h) (n : Inside A f q)
    (t : after A f < limit f m h) : quoteAll B (priceStop B) E f = quoteAll A (priceStop A) D f := by
  have u := issuer_before w.same ((n.elim Eq.le (fun b => b.left.le)).trans_lt w.last.earlier) p
  rw [quote_at p,quote_at u,early_bodies w o k c r z e a x0 p n t]
end
end R5Z.Fee.Pieces
