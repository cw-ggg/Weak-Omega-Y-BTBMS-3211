import R5ZBareReverseExact
import R5ZBareReverseFixed
/-! 只需沿保留 Q 的原生孩子检查表转移。右边允许非数字表和重选行根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareReverse
open R5ZHZYBare (middle Q)
open R5TriProbe (R)
open R5PointAnchor (child)
open R5WReselectReview (Cut)
open OneY.Normalization OneY.Normalization.Table
open Ordinal
noncomputable section
variable {n : ℕ} {x z u : Cut} {A B : Table}

def Maps (B A : Table) := Into B A ∨ B.n ≤ A.n ∧ Fit B A B.n

theorem Maps.le (h : Maps B A) : B.rho ≤ A.rho := by
  rcases h with m|⟨l,f⟩
  · exact m.le
  exact ((f.restrict (Same.refl _ _) (take_same A B.n) le_rfl).le
    (by rw [take_n,Nat.min_eq_left l])).trans (take_le _ _)

def Pay (B A : Table) (u z : Cut) :=
  (∃ D, Desc D A ∧ Maps B D) ∨ Maps B A ∧ u.val.val < z.val.val

structure Track (n : ℕ) where
  holds : Cut → Table → Cut → Prop
  small : ∀ ⦃x A z⦄, holds x A z → z.val.val < middle n
  step : ∀ ⦃x A z⦄, Extends n x → holds x A z → ∀ k, Extends n (child x k) →
    ∃ B u, holds (child x k) B u ∧ Pay B A u z

def value (n : ℕ) (A : Table) (z : Cut) := R (Q n) * A.rho + R z

theorem ceiling (h : z.val.val < middle n) {β : Ordinal.{0}} (l : A.rho < β) :
    value n A z < R (Q n) * β := by
  have sm : R z < R (Q n) := by rw [R5TriProbe.compare,R5ZHZYBare.rawQ];exact h
  apply lt_of_lt_of_le (add_lt_add_right sm _)
  rw [←Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt l) _

theorem Pay.lt (a : Pay B A u z) (h : u.val.val < middle n) : value n B u < value n A z := by
  rcases a with ⟨D,d,f⟩|⟨m,l⟩
  · exact (ceiling h (f.le.trans_lt (desc_lt d))).trans_le (self_le_add_right _ _)
  exact (add_le_add_left (mul_le_mul_right m.le _) _).trans_lt
    (add_lt_add_right ((R5TriProbe.compare _ _).mpr l) _)

theorem Track.bound (t : Track n) (e : Extends n x) (h : t.holds x A z) :
    R x ≤ R (Q n) + value n A z := by
  induction x using (InvImage.wf R wellFounded_lt).induction generalizing A z with
  | h x ih =>
    apply le_of_not_gt
    intro l
    obtain ⟨k,p⟩ := R5PointAnchor.cofinal l
    have nz : R5PointAnchor.code x ≠ .nil := by
      intro w;rw [R5PointAnchor.rank_nil w] at l;exact l.not_ge bot_le
    have d := R5PointAnchor.smaller nz k
    have f := ext_iff.mpr ⟨(self_le_add_right _ _).trans p,d.trans (ext_iff.mp e).2⟩
    obtain ⟨B,u,g,s⟩ := t.step e h k f
    exact p.not_gt ((ih (child x k) d f g).trans_lt (add_lt_add_right (s.lt (t.small g)) _))

theorem Track.force (t : Track n) (h : t.holds (slot n) A z) : R (slot n) ≤ A.rho := by
  have b := t.bound (inside_power n 1) h
  have a := isPrincipal_add_omega0_opow (R (slot n))
  have m := isPrincipal_mul_omega0_opow_opow (R (slot n))
  have fix : ω ^ R (slot n) = R (slot n) := fixed_power n 1
  rw [fix] at a
  rw [fix,fix] at m
  have l := space n
  have sm : R z < R (Q n) := by rw [R5TriProbe.compare,R5ZHZYBare.rawQ];exact t.small h
  exact le_of_not_gt fun p => b.not_gt (a l (a (m l p) (sm.trans l)))

theorem Track.width (t : Track n) (h : t.holds (slot n) A z) (s : Single A A.n) : n+2 < A.n := by
  apply lt_of_not_ge
  intro le
  exact (space n).not_ge ((t.force h).trans ((s.bound le).trans (R5ZHZYBare.squeeze n)))
end
end R5ZBareReverse
