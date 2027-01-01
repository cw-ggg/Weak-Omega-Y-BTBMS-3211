import R5ZSelfWidePeaks
/-! 以任一较小真支为区间长度，所有周期里的验史合用一个真后代坐标。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfWide
open R5ZSelfReverse (slim gate Ext Ticket pick screen Tracks)
open R5ZFullPairRank.Height (relation)
open R5ZSelfPeak (row)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OneY.Normalization (rank rank_interval)
open OneY.Numeric (ExpansionPath)
open Ordinal
noncomputable section
variable {n i j m : ℕ}

def origin (n : ℕ) : ℕ → Cut
  | 0 => slim n
  | m+1 => post n m

theorem origin_in (n m : ℕ) : Ext n (origin n m) := by
  cases m with
  | zero => exact R5ZSelfReverse.interval.mpr ⟨le_rfl,R5ZSelfReverse.space _⟩
  | succ m => exact inside n (m+1)

def Near (n i : ℕ) (x : Cut) : Prop := ∃ m, R (origin n m) ≤ R x ∧
    R x < R (origin n m) + rank (row i)

abbrev Window (n i : ℕ) := {u : Ticket n // Near n i (pick u)}

def prior (n i : ℕ) (u v : Window n i) := relation (screen n).order u.val v.val

open scoped Classical in
def time (u : Window n i) := Nat.find u.property

theorem chosen (u : Window n i) : R (origin n (time u)) ≤ R (pick u.val) ∧
    R (pick u.val) < R (origin n (time u)) + rank (row i) := by
  classical
  exact Nat.find_spec u.property

theorem time_le (u : Window n i) (a : R (origin n m) ≤ R (pick u.val))
    (b : R (pick u.val) < R (origin n m) + rank (row i)) : time u ≤ m := by
  classical
  exact Nat.find_min' u.property ⟨a,b⟩

theorem origin_inc (n : ℕ) : StrictMono (fun m => R (origin n m)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  cases m with
  | zero => exact post_lower n 0
  | succ m => exact post_inc n (Nat.lt_succ_self m)

theorem ordered {u v : Window n i} (h : prior n i u v) : time u ≤ time v := by
  have b := (R5ZSelfReverse.earlier_iff _ _).mp h
  have l : R (pick u.val) ≤ R (pick v.val) := b.elim LT.lt.le (fun h => le_of_eq (congrArg R h.1))
  by_contra! e
  exact e.not_ge (time_le u ((origin_inc n e).le.trans (chosen u).1) (l.trans_lt (chosen v).2))

def tailCost (u : Window n i) :=
  ω * (R (pick u.val) - R (origin n (time u))) + (u.val.val : O)

def cost (u : Window n i) := rank (row i) * (time u : O) + tailCost u

theorem tail_small (u : Window n i) : tailCost u < rank (row i) := by
  have e := Ordinal.add_sub_cancel_of_le (chosen u).1
  have a := (add_lt_add_iff_left _).mp (e.trans_lt (chosen u).2)
  have b := omega_small (row_fixed i)
  exact add_small (row_fixed i) (mul_small (row_fixed i) b a) ((natCast_lt_omega0 _).trans b)

theorem below (u : Window n i) (h : i < j) : cost u < rank (row j) :=
  add_small (row_fixed j) (mul_small (row_fixed j) (row_inc h)
    ((natCast_lt_omega0 _).trans (omega_small (row_fixed j)))) ((tail_small u).trans (row_inc h))

theorem advance_cost {u v : Window n i} (h : prior n i u v) : cost u < cost v := by
  rcases (ordered h).eq_or_lt with e|l
  · rw [cost,cost,e,add_lt_add_iff_left,tailCost,tailCost,e]
    rcases (R5ZSelfReverse.earlier_iff _ _).mp h with a|⟨a,b⟩
    · have c := (chosen u).1
      rw [e] at c
      have q : R (pick u.val) - R (origin n (time v)) < R (pick v.val) - R (origin n (time v)) := by
        rw [←add_lt_add_iff_left (R (origin n (time v))),Ordinal.add_sub_cancel_of_le c,
          Ordinal.add_sub_cancel_of_le (chosen v).1];exact a
      apply lt_of_lt_of_le (add_lt_add_right (natCast_lt_omega0 _) _)
      rw [←Ordinal.mul_succ]
      exact (mul_le_mul_right (Order.succ_le_of_lt q) _).trans (self_le_add_right _ _)
    rw [a];exact add_lt_add_right (Nat.cast_lt.mpr b) _
  apply lt_of_lt_of_le (add_lt_add_right (tail_small u) _)
  rw [←R5ZSelfReverse.Mixed.edge]
  exact (mul_le_mul_right (Nat.cast_le.mpr l) _).trans (self_le_add_right _ _)

theorem single (n : ℕ) (h : i < j) : ∃ f : Window n i → ZeroY.Expr,
    (∀ u, ExpansionPath (row j) (f u) ∧ rank (f u) < rank (row j)) ∧
    ∀ u v, prior n i u v → ZeroY.ExprLt (OneY.Normalization.Machine.normalizeLarge (f u))
      (OneY.Normalization.Machine.normalizeLarge (f v)) := by
  choose f a e using fun u : Window n i => rank_interval _ _ (below u h).le
  refine ⟨f,fun u => ⟨a u,(e u).trans_lt (below u h)⟩,?_⟩
  intro u v k
  rw [OneY.Normalization.Machine.normalizeLarge_lt,e,e]
  exact advance_cost k

theorem native (n : ℕ) (h : i < j) : Tracks (prior n i) n (row j) := by
  obtain ⟨f,p,q⟩ := single n h
  exact ⟨1,fun u _ => .inr (f u),fun u _ => (p u).1,fun u v k => ⟨0,q u v k⟩⟩
end
end R5ZSelfWide
