import R5WChartDue

/-! Exact endpoints and the left/right prefix tests for internally finite rows. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  (P : Source H n X) (D : Five H (n+2))

theorem first_due (i : Num V) : bareDue P i ≤ first P ↔
    (letI := numOrder H; i < num H 1) := by
  letI := numOrder H
  have t : Longer H (bump H i) ↔ ¬ i < num H 1 := by
    unfold Longer
    rw [bump_cast,lt_next_iff,not_lt]
    exact (cast_strict H).le_iff_le
  unfold bareDue
  split <;> rename_i h
  · exact iff_of_false (not_le.mpr (by_row P (by simp [row,empty,first,site,single]))) (t.mp h)
  exact iff_of_true le_rfl (not_not.mp (mt t.mpr h))

namespace Groups
variable {B : Rows H} (W : Groups B L) (p : ∀ i, R5WLogic.Prices (L i))

theorem early {e : Event (W.source p)} (l : e ≤ middle (W.source p)) (r : Old V) (i : Num V) :
    letI := numOrder H
    i < (W.scan D p).cut e r ↔ i < B.clear r ∧ bareDue (W.source p) i ≤ e := by
  letI := numOrder H
  rw [Scan.slot]
  change i < B.len r ∧ W.due p r i ≤ e ↔ _
  unfold due
  split <;> rename_i h
  · exact iff_of_false (fun m => (m.2.trans l).not_gt (by_row _ (by simp [row,middle,paid,site,single])))
      (fun m => h.1.not_gt m.1)
  exact ⟨fun m => ⟨lt_of_not_ge fun a => h ⟨a,m.1⟩,m.2⟩,fun m => ⟨m.1.trans_le (B.le r),m.2⟩⟩

theorem first_cut (r : Old V) : letI := numOrder H
    (W.scan D p).cut (first (W.source p)) r = min (B.clear r) (num H 1) := by
  letI := numOrder H
  have h (i) := (W.early D p (bottom _ _) r i).trans
    ((and_congr Iff.rfl (first_due _ _)).trans lt_min_iff.symm)
  exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false)
    (le_of_not_gt fun l => ((h _).mpr l).false)

theorem middle_cut (r : Old V) : (W.scan D p).cut (middle (W.source p)) r = B.clear r := by
  letI := numOrder H
  have h (i) := (W.early D p le_rfl r i).trans (and_iff_left (bare_before _ _).le)
  exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false)
    (le_of_not_gt fun l => ((h _).mpr l).false)

theorem positive (x y : B.Occ) (b : Bool) :
    letI := numOrder H
    x.val.2 < (W.scan D p).cut (paid (W.source p) y b) x.val.1 ↔
      W.word x < W.word y ∨ W.word x = W.word y ∧ b = true := by
  letI := numOrder H
  rw [Scan.slot]
  change x.val.2 < B.len x.val.1 ∧ W.due p x.val.1 x.val.2 ≤ _ ↔ _
  rw [and_iff_right x.property.2,due,dif_pos x.property,← not_lt,W.paid_iff p y x b true]
  cases b
  · simp only [Bool.false_lt_true,and_true,Bool.false_eq_true,and_false,or_false]
    exact (not_congr le_iff_lt_or_eq.symm).trans not_le
  simp only [lt_self_iff_false,and_false,or_false,and_true]
  exact not_lt.trans le_iff_lt_or_eq

end Groups
end
end R5WChart
