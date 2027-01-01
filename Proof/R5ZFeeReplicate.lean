import R5ZFeeQuoteAll
/-! §7.1 两张实际试写表的副列切口，由真实底树的唯一整段分解移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {x y i n q d f m : ℕ} {g h H : Addr} {s : Symbol} {L : List (ℕ × ℕ)}
local notation "μ" => push q d

def moveRange (d : ℕ) (z : ℕ × ℕ) := (z.1+d,z.2+d)

variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b

theorem RootRange.shifted (k : q < x) (r : RootRange A s x y) :
    RootRange B (s.map (moved q d)) (x+d) (y+d) := by
  refine ⟨by rw [every_copy w a b k,r.starts],Nat.add_lt_add_right r.nonempty _,
    by have := r.bound;omega,?_⟩
  intro i
  rcases le_or_gt i (x+d) with l|l
  · exact iff_of_false (fun u => l.not_gt u.left) (fun t => l.not_gt t.1)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  rw [below_all w a b (by omega : q < j) k.le,r.span]
  omega

theorem Replicas.shifted (k : q < x) (r : Replicas A s x L n) :
    Replicas B (s.map (moved q d)) (x+d) (L.map (moveRange d)) (n+d) := by
  induction r with
  | nil v =>
    apply Replicas.nil
    rw [every_copy w a b k];exact fun y => v ((map_strict (moved_strict q d)).injective y)
  | cons r _ ih => exact .cons (r.shifted w a b k) (ih (k.trans r.nonempty))

theorem raw_shift (o : A.Ordered) (p : 0 < q) (k : q ≤ f) (t : after A f < limit f m h) :
    rawRanges B (f+d) (μ m) (h.map (μ)) = (rawRanges A f m h).map (moveRange d) ∧
    rawStop B (f+d) (μ m) (h.map (μ)) = rawStop A f m h + d := by
  have v := (raw_ranges o t).shifted w a b (by omega)
  rw [mirror_copy p k,Nat.add_right_comm f 1 d] at v
  exact (raw_ranges w.ord ((test_copy w a b p k m h).mpr t)).unique v
end
end R5Z.Fee
