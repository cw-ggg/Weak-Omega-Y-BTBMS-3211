import R5SeriesFigureArchPrice

/-! 真实地址 4、6 恰为严格高于底项的首个 ε 枚举不动点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open Ordinal
open scoped Ordinal
open R5PointAnchor (increasing rank_limit)
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_fixed epsilonAbove_le)

def zeta (α : Ordinal.{0}) := nfp eps (Order.succ α)

theorem zeta_gt (α : Ordinal.{0}) : α < zeta α := Order.succ_le_iff.mp (le_nfp _ _)

theorem zeta_eq (α : Ordinal.{0}) : eps (zeta α) = zeta α := nfp_fp normal _

theorem zeta_le {α β : Ordinal.{0}} (l : α < β) (f : eps β = β) : zeta α ≤ β :=
  nfp_le_fp normal.strictMono.monotone (Order.succ_le_iff.mpr l) f.le

theorem fp_eps {α : Ordinal.{0}} (f : eps α = α) : ω ^ α = α := by
  have e := fixed α;rw [f] at e;exact e

namespace Peak
variable (f : Peak K v z y x w t) (l : t.val.val < (Ord.V (K+1) 2).val.val)
include f

theorem zero : R (child t 0) = epsilonAbove (R z) := by
  have k := Nest.raw_inj (f.base.trans f.step.eq)
  rw [k.2,f.step.rank]

include l

theorem child_rank (n : ℕ) : R (child t (n+1)) = eps (R (child t n)) := by
  obtain ⟨α,e⟩ := coord f.step.base.fixed.fixed
  have p := f.link l n
  have g := price K _ p e
  have k : ω ^ R (child t n) = R (child t n) := by
    cases n with
    | zero => rw [f.zero];exact epsilonAbove_fixed _
    | succ n => exact (f.link l n).level.fixed.fixed
  have h : α < ω ^ R (child t n) := by
    rw [k]
    have d : R z < R (child t 0) := by rw [f.zero];exact epsilonAbove_lt _
    exact (normal.strictMono.le_apply.trans_eq e.symm).trans_lt (d.trans_le
      ((increasing f.active).monotone (Nat.zero_le n)))
  rw [add_omega0_opow h,k] at g;exact g

theorem rank : R t = zeta (R z) := by
  have k := rank_limit f.active
  apply le_antisymm
  · rw [k];apply Ordinal.iSup_le;intro n
    induction n with
    | zero => rw [f.zero];exact epsilonAbove_le (zeta_gt _) (fp_eps (zeta_eq _))
    | succ n ih => rw [f.child_rank l n];exact (normal.strictMono.monotone ih).trans_eq (zeta_eq _)
  refine zeta_le ((epsilonAbove_lt _).trans_eq f.zero.symm |>.trans (R5PointAnchor.smaller f.active.ne _)) ?_
  apply le_antisymm _ normal.strictMono.le_apply
  rw [k,normal.map_iSup bddAbove_of_small];apply Ordinal.iSup_le;intro n
  rw [← f.child_rank l];exact Ordinal.le_iSup _ (n+1)

end Peak

theorem High.rank (m : Mark K j r p s) (g : High K s) :
    ∃ v z w t, s = raw v z ∧ peak s = raw w t ∧ R (child t 0) = epsilonAbove (R z) ∧
      (∀ n, R (child t (n+1)) = eps (R (child t n))) ∧ R t = zeta (R z) := by
  have l := (g.short m).2
  obtain ⟨_,_,_,_,_,_,rfl,f⟩ := g
  rw [f.eq] at l
  exact ⟨_,_,_,_,rfl,f.eq,f.zero,f.child_rank l,f.rank l⟩

end
end R5Series.Figure.Gate.Arch
