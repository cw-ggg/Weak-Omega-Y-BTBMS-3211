import R5ZSelfReverseRoutes
/-! 标尺支位移的必要条件以及精确的层数障碍。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReverse
open OneY.Numeric OneY.Normalization
open R5ZFullPairRank.Height (position calibration below)
open R5ZSelfPeak (strong row)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open R5ZSelfRank (src dst)
open Ordinal
noncomputable section
variable {n m : ℕ} {s : ZeroY.Expr}

theorem scale (n : ℕ) : rank (ZeroY.Expr.seed (n+2)) = OneY.PairPTO.seedRank (n+2) :=
  (calibration n).symm.trans (position n)

theorem floors (n : ℕ) : rank (ZeroY.Expr.seed 3) < R (gate (n+1)) ∧
    R (gate (n+1)) < rank (ZeroY.Expr.seed 4) := by
  rw [scale 1,scale 2,←exact_order];exact threshold n

theorem level (h : Routes (n+1) s) : ∃ k q i j, (code s) k q i j ∧ 2 ≤ k := by
  have l := (floors n).1.trans_le (force h)
  rw [←Table.code_rank s] at l
  have t := mt (below (n:=2)).mpr l.not_gt
  push Not at t;exact t

theorem available (n : ℕ) : ∃ t, Generated t ∧ Routes (n+1) t ∧
    (∀ ⦃k q i j⦄, (code t) k q i j → k < 3) ∧ ∃ q i j, (code t) 2 q i j := by
  obtain ⟨t,p,e⟩ := rank_interval _ _ (floors n).2.le
  have r : Routes (n+1) t := supply e.ge
  have u := (below (n:=3)).mp ((Table.code_rank t).trans_lt (e.trans_lt (floors n).2))
  obtain ⟨k,q,i,j,a,b⟩ := level r
  obtain rfl : k = 2 := by have := u a;omega
  exact ⟨t,⟨4,p⟩,r,u,q,i,j,a⟩

theorem short (n : ℕ) : R (gate n) < R dst := (upper n).trans (R5ZSelfWindow.below n)

theorem chain : StrictMono (fun n => R (gate n)) := strictMono_nat_of_lt_succ
  (fun n => (later n).trans (space _))

theorem thin (n : ℕ) : rank (row n) < R (gate (n+3)) := (squeezed n).trans_lt (space _)

theorem width (h : Routes n (row m)) : n < m+3 :=
  chain.lt_iff_lt.mp ((force h).trans_lt (thin m))

theorem blocked (n : ℕ) : ¬ Routes (n+3) (row n) := fun h => lt_irrefl _ (width h)

theorem branch (m : ℕ) : rank (row m) < rho src := by
  rw [←R5ZSelfPeak.value]
  exact step_lt (step_iff_nonempty.mpr ⟨by decide,m,rfl⟩)

theorem below_source : R (gate n) < rho src ↔ ∃ m, Routes n (row m) := by
  constructor
  · rw [←R5ZSelfPeak.value,lt_iff_step]
    rintro ⟨t,p,l⟩
    obtain ⟨_,m,rfl⟩ := step_iff_nonempty.mp p
    exact ⟨m,supply l⟩
  rintro ⟨m,h⟩;exact (force h).trans_lt (branch m)
end
end R5ZSelfReverse
