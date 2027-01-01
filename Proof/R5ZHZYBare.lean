import R5ZHZYBareShape
/-! 窗口内只比较实际原字。弱字可以重用，平局按低于中间点的普通森林消歧。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZHZYBare
open R5ZFullPairRank (dst y target)
open R5ZYLiftPosition (point)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal
noncomputable section

structure Labels (n : ℕ) (top : GeneratedExpr) where
  word : Band n → GeneratedExpr
  tie : Band n → Cut
  early : ∀ x, (word x).val.val < top.val.val
  small : ∀ x, (tie x).val.val < middle n
  order : ∀ x z, x.val.val.val < z.val.val.val →
    (word x).val.val < (word z).val.val ∨
    (word x).val.val = (word z).val.val ∧ (tie x).val.val < (tie z).val.val

variable {n : ℕ} {top : GeneratedExpr}

def labelValue (F : Labels n top) (x : Band n) := R (Q n) * rho (F.word x) + R (F.tie x)

theorem bound (F : Labels n top) (x : Band n) {b : Ordinal.{0}} (lt : rho (F.word x) < b) :
    labelValue F x < R (Q n) * b := by
  have sm : R (F.tie x) < R (Q n) := by rw [R5TriProbe.compare,rawQ];exact F.small x
  apply lt_of_lt_of_le (add_lt_add_right sm _)
  rw [←Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt lt) _

theorem inc (F : Labels n top) (x z : Band n) (lt : R x.val < R z.val) :
    labelValue F x < labelValue F z := by
  rcases F.order x z ((R5TriProbe.compare _ _).mp lt) with h|⟨e,l⟩
  · exact (bound F x ((R5Global.less _ _).mpr h)).trans_le (self_le_add_right _ _)
  have eq : F.word x = F.word z := Subtype.ext (Subtype.ext e)
  rw [labelValue,labelValue,eq]
  exact add_lt_add_right ((R5TriProbe.compare _ _).mpr l) _

theorem force (F : Labels n top) : R (T n) ≤ rho top := by
  have h := band_bound (labelValue F) (inc F)
    (fun x => bound F x ((R5Global.less _ _).mpr (F.early x)))
  have a := isPrincipal_add_omega0_opow (R (T n))
  have m := isPrincipal_mul_omega0_opow_opow (R (T n))
  rw [fixed_T] at a
  rw [fixed_T,fixed_T] at m
  have l : R (Q n) < R (T n) := middle_lt n
  exact le_of_not_gt fun b => h.not_gt (a l (m l b))

theorem strict_index {j : ℕ} (F : Labels n (y false j)) : n < j :=
  (R5ZFullPairRank.steps false).1.lt_iff_lt.mp ((gap n).1.trans_le (force F))

theorem forbidden (n : ℕ) : IsEmpty (Labels n (y false n)) :=
  ⟨fun F => (Nat.lt_irrefl _) (strict_index F)⟩

theorem reverse (h : ∀ i, ∃ n, i ≤ n ∧ Nonempty (Labels n (point false))) :
    R (dst 0 false) ≤ rho (point false) := by
  rw [R5PointAnchor.rank_limit (R5ZFullPairRank.live 0 false)]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,le,⟨F⟩⟩ := h i
  have l : R (A i) ≤ R (A n) := (R5PointAnchor.increasing (R5ZFullPairRank.live 0 false)).monotone le
  exact l.trans (((left n).trans (middle_lt n)).le.trans (force F))

theorem equality (h : ∀ i, ∃ n, i ≤ n ∧ Nonempty (Labels n (point false))) :
    R5Translator.EqualRank [1,3,9] (target 0 false) :=
  R5ZHZYMountain.Joint.remaining_bare.mpr (reverse h)
end
end R5ZHZYBare
