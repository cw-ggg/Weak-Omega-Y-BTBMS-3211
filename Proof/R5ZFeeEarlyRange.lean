import R5ZFeeEarlySignal
/-! 早根私段越过试写根的唯一剩余情形是试写根在某一副列的真后裔中。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B C : Table} {q d j x i u v m f y : ℕ} {g h : Addr} {L : List (ℕ × ℕ)} {s : Symbol}

theorem Replicas.inside (k : Replicas A s u L v) (l : u ≤ q) (b : q < v) :
    ∃ x y, (x,y) ∈ L ∧ x ≤ q ∧ q < y := by
  induction k with
  | nil => omega
  | @cons x y z V _ _ ih =>
    rcases lt_or_ge q y with t|t
    · exact ⟨x,y,List.mem_cons_self,l,t⟩
    obtain ⟨a,c,w,k,j⟩ := ih t b
    exact ⟨a,c,List.mem_cons_of_mem _ w,k,j⟩

theorem Replicas.same (k : Replicas A s u L v) (t : A.Same B x) (o : B.Ordered)
    (b : x < B.n) (l : v < x) : Replicas B s u L v := by
  induction k with
  | nil e => exact .nil (by rw [← Pieces.records_before t l];exact e)
  | cons a r ih =>
    have n := (r.end_le a.bound).1.trans_lt l
    refine .cons ⟨(Pieces.records_before t (a.nonempty.trans n)).symm.trans a.starts,a.nonempty,
      (n.trans b).le,?_⟩ (ih l)
    intro i
    rcases lt_or_ge i x with w|w
    · exact (show B.BelowCol _ i ↔ A.BelowCol _ i from exists_congr fun _ => (t w).symm).trans (a.span i)
    refine iff_of_false ?_ (fun y => (n.le.trans w).not_gt y.2)
    intro k
    obtain ⟨_,v⟩ := interval o (.inr k) a.nonempty (n.le.trans w)
    exact lt_irrefl _ ((a.span _).mp ⟨_,(t n).mpr v⟩).2

namespace Pieces

def InReplica (A : Table) (q f m : ℕ) (h : Addr) :=
  ∃ u v, (u,v) ∈ rawRanges A f m h ∧ u < q ∧ q < v

theorem early_range (w : Window A B q d g) (o : A.Ordered) (k : First C q d j)
    (c : C.Same A (q+d)) (r : C.Ordered) (z : C g q (q+d)) (e : publicRow ≤ g)
    (p : Issuer A f m h) (t : after A f < limit f m h) (n : Inside A f q) :
    rawStop A f m h ≤ q ∨ InReplica A q f m h ∧ ¬ A secondRow m q := by
  obtain ⟨_,a,b⟩ := w.raised
  have l : f < q := by
    rcases n with rfl|u
    · exact (test_end (at_next o a.bit) (first_lt.trans ((public_lt.trans_le e).trans b)) m h t).elim
    exact u.left
  rcases le_or_gt (rawStop A f m h) q with v|v
  · exact .inl v
  have y := raw_ranges o t
  obtain ⟨u,v,j,t0,k0⟩ := y.inside l v
  have u0 := (y.range j).1
  obtain ⟨m0,b0⟩ := early_signal w o k c r z e p t t0 u0.starts
  have d0 := ((mirror_iff p).mp u0.starts).choose_spec.1
  obtain ⟨_,y0⟩ := (u0.span _).mpr ⟨m0,k0⟩
  have h0 := Table.lower y0 (Table.dest d0.lowChild.bit) (ground_le (Table.valid y0))
  have j0 := p.direct.1.left.trans d0.direct.1.left
  exact .inr ⟨⟨_,_,j,m0,k0⟩,fun c => first_lt.not_ge (silent_inside o h0 j0 b0 le_rfl j0.le c)⟩
end Pieces
end
end R5Z.Fee
