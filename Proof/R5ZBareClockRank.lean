import R5ZBareClockSeed
import OneYTruth.PairPTO.Exact
/-! 两层原回合关系只更换初值，其秩的上确界恰为弱 139。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open R5ZFullPairRank.Copy
open Ordinal
variable {n m x y : ℕ} {D : Scores} {f : ℕ → ℕ} {v : ZeroY.Expr}

def first : Scores := fun i x y => if i = 0 then x+1 else if x = y then min x 1 + 1 else 1
abbrev startAt (m : ℕ) := (m,first)
theorem ready (m : ℕ) : Flat m first := by
  constructor
  · intros;rfl
  intro x y l _;simp [first,l.ne]

theorem reads (n : ℕ) : Reads 2 (t false n) first := by
  intro i x y l xy yn
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact (low_score xy yn).symm
  rcases xy.eq_or_lt with rfl|p
  · rw [scores,score_diag]
    cases x with
    | zero => exact congrArg Nat.succ (TowerReconstruction.height_zero _).symm
    | succ x =>
      rw [first,if_neg (by decide : (1 : ℕ) ≠ 0),if_pos rfl,min_eq_right (by omega : 1 ≤ x+1)]
      exact congrArg Nat.succ (capHeight (Nat.zero_lt_succ x) yn).symm
  change first 1 x y = matrix n 1 x y
  rw [high_score p yn];simp [first,p.ne]

theorem accessible (a : Port 1 2 m D f v) (b : Top m D f v) : Acc (R 2) (m,D) := by
  induction v using (InvImage.wf OneY.Normalization.rank wellFounded_lt).induction generalizing m D f with
  | h v ih =>
    constructor
    rintro ⟨l,E⟩ p
    obtain ⟨g,w,d,u,z⟩ := run a b p
    exact ih w (OneY.Normalization.descent_lt d) u z

theorem bound {z : ℕ × Scores} (h : Acc (R 2) z) (a : Port 1 2 z.1 z.2 f v) (b : Top z.1 z.2 f v) :
    h.rank ≤ OneY.Normalization.rank v := by
  induction h generalizing v f with
  | intro z l ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨c,p⟩
    obtain ⟨g,w,d,u,e⟩ := run a b p
    exact Order.succ_le_iff.mpr ((ih c p u e).trans_lt (OneY.Normalization.descent_lt d))

theorem acc (m : ℕ) : Acc (R 2) (startAt m) := by
  obtain ⟨v,_,a,b⟩ := opening (ready (m+1))
  exact accessible a b

noncomputable def clock (m : ℕ) := (acc m).rank

theorem upper (m : ℕ) : clock m < OmegaY.PTO.rho (R5ZFullPairRank.y false (2*m+3)) := by
  obtain ⟨v,p,a,b⟩ := opening (ready (m+1))
  rw [←R5ZHZYBare.calibrated,show 2*m+3 = width (m+1) by unfold width;omega]
  exact (bound (acc m) a b).trans_lt (OneY.Normalization.descent_lt p)

theorem base : w false = power 2 2 := ZeroY.Expr.ext R5ZYLiftPosition.second.1.symm

def branch (n : ℕ) : GeneratedExpr := ⟨t false n,3,by rw [t,base];exact (ExpansionPath.single (ZeroY.Expr.seed 3) 2).tail n⟩

theorem lower_bound (n : ℕ) : OmegaY.PTO.rho (R5ZFullPairRank.y false n) ≤ clock (n+2) := by
  have h : Shallow 2 (t false n) := by rw [t,base];exact Shallow.expand (power_shallow 2 2) n
  have r : rho (branch n) = OmegaY.PTO.rho (R5ZFullPairRank.y false n) :=
    (OmegaY.Normalization.Bridge.y_pos (branch n)).trans (R5ZHZYBare.calibrated n)
  rw [←r,←size false n]
  exact rank_ge_native (native_pays 2) (t:=branch n) (acc _) h (reads n)

theorem strict : StrictMono clock := by
  intro n m l
  exact Acc.rank_lt_of_rel (acc m) (show R 2 (startAt n) (startAt m) from ⟨_,_,_,.refl,l,rfl⟩)

theorem exact_clock : (⨆ m, clock m) = OmegaY.PTO.rho (R5ZYLiftPosition.point false) := by
  rw [←(R5ZFullPairRank.steps false).2]
  apply le_antisymm <;> apply Ordinal.iSup_le
  · intro m;exact (upper m).le.trans (Ordinal.le_iSup (fun i => OmegaY.PTO.rho (R5ZFullPairRank.y false i)) _)
  intro n;exact (lower_bound n).trans (Ordinal.le_iSup clock _)
end R5ZBareClock
