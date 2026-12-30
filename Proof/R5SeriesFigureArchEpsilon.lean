import R5SeriesFigureArchStack

/-! ε 数的下标算术。一个可无限重复的闭段将下标增加量右乘 ω。 -/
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
open OneY.PairPTO (epsilonAbove)
variable {α β γ : Ordinal.{0}}

def eps : Ordinal.{0} → Ordinal.{0} := deriv (fun a => ω ^ a)

theorem normal : Order.IsNormal eps := isNormal_deriv _

theorem fixed (α : Ordinal.{0}) : ω ^ eps α = eps α := deriv_fp (isNormal_opow one_lt_omega0) _

theorem coord (h : ω ^ α = α) : ∃ β, α = eps β := by
  obtain ⟨β,k0⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr h;exact ⟨_,k0.symm⟩

theorem after (α : Ordinal.{0}) : eps (α+1) = epsilonAbove (eps α) := by
  rw [← Order.succ_eq_add_one];exact deriv_succ _ _

theorem normal_price (α : Ordinal.{0}) : Order.IsNormal (fun β : Ordinal.{0} => eps (α + ω ^ β)) :=
  normal.comp ((isNormal_add_right _).comp (isNormal_opow one_lt_omega0))

theorem sum_nat (α β : Ordinal.{0}) (g : 0 < β) :
    (⨆ n : ℕ, eps (α + β * (n : Ordinal.{0}))) = eps (α + β * ω) := by
  have h : Order.IsNormal (fun z => eps (α + β * z)) :=
    normal.comp ((isNormal_add_right _).comp (isNormal_mul_right g))
  rw [← iSup_natCast];exact (h.map_iSup bddAbove_of_small).symm

theorem sum_pos (α β : Ordinal.{0}) (g : 0 < β) :
    (⨆ n : ℕ, eps (α + β * (n+1 : Ordinal.{0}))) = eps (α + β * ω) := by
  have h : Order.IsNormal (fun z => eps (α + β * z)) :=
    normal.comp ((isNormal_add_right _).comp (isNormal_mul_right g))
  rw [← sum_nat _ _ g]
  apply le_antisymm <;> apply Ordinal.iSup_le <;> intro n
  · simpa only [Nat.cast_succ] using Ordinal.le_iSup (fun k : ℕ => eps (α + β * k)) (n+1)
  exact (h.strictMono.monotone (show (n : Ordinal.{0}) ≤ n+1 from le_self_add)).trans
    (Ordinal.le_iSup (fun k : ℕ => eps (α + β * (k+1 : Ordinal.{0}))) n)

theorem finite (α : Ordinal.{0}) (n : ℕ) : epsilonAbove^[n] (eps α) = eps (α+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc,after]

theorem jump (α : Ordinal.{0}) : Cycle.jump (eps α) = eps (α + ω) := by
  unfold Cycle.jump
  simp only [finite,Nat.cast_succ]
  simpa only [one_mul] using sum_pos α 1 zero_lt_one

theorem unit_price (m : Holds K (raw v z) (Gate.unit K)) (h : R z = eps α)
    (e : roof (raw v z) (Gate.unit K) = raw w t) : R t = eps (α + ω) := by
  obtain ⟨_,_,k0,g⟩ := m.jump.next_rank
  rw [roof_unit] at e
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj (k0.symm.trans e)
  rw [g,h,jump]

end
end R5Series.Figure.Gate.Arch
