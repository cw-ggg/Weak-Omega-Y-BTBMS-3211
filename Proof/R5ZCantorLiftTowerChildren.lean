import R5ZCantorLiftTowerAll
import R5ZConfirmed
import R5ZTowerTermChecks
/-! The two native fundamental sequences at the same parent rank. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Tower
open R5WReselectReview (Cut)
open R5ZFullPairRank (target dst eq_iff)
open R5TriProbe (L node child R compare increasing_A)
open R5Translator (EqualRank)
open R5ZYLiftPosition (b increasing)
open OmegaY.PTO (rho)
open R5ZTowerTerm (decideY decideBT decideY_graph decideBT_graph)

theorem start : ∃ t : Cut, t.val.val = output 0 ∧ rho (R5ZYLiftPosition.weak 0) = R t := by
  obtain ⟨s,t,h,e,q⟩ := R5Z.Confirmed.row_2.2.2
  have a : s = R5ZYLiftPosition.weak 0 := Subtype.ext (Subtype.ext (h.trans R5ZYLiftPosition.small.2.1.symm))
  exact ⟨t,e,a ▸ q⟩

noncomputable def image : ℕ → Cut
  | 0 => start.choose
  | 1 => node 0
  | k+2 => dst k true

theorem image_word (i : ℕ) : (image i).val.val = output i := by
  match i with
  | 0 => exact start.choose_spec.1
  | 1 => rfl
  | k+2 => exact R5ZFullPairRank.raw k true

theorem decided (i : ℕ) : decideY (b i) = some (output i) ∧ decideBT (output i) = some (b i) :=
  ⟨decideY_graph.mpr ⟨1,(all 0 i).1⟩,decideBT_graph.mpr ⟨⟨image i,(image_word i).symm⟩,1,(all 0 i).2⟩⟩

theorem initial : rho (R5ZYLiftPosition.weak 0) = R (image 0) ∧ rho (R5ZYLiftPosition.weak 1) = R (image 1) :=
  ⟨start.choose_spec.2, (eq_iff (s:=R5ZYLiftPosition.weak 1) (t:=node 0) R5ZYLiftPosition.small.2.2.2 rfl).mp
    (seed 0 0).2.2⟩

theorem floor (i : ℕ) : rho (R5ZYLiftPosition.weak i) ≤ R (image i) := by
  match i with
  | 0 => exact initial.1.le
  | 1 => exact initial.2.le
  | k+2 => exact (window k).1

theorem image_inc : StrictMono (fun i => R (image i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  match i with
  | 0 => rw [←initial.1,←initial.2];exact increasing.2.2.1 (Nat.lt_succ_self _)
  | 1 => rw [←initial.2];exact (increasing.2.2.1 (Nat.lt_succ_self 1)).trans_le (floor 2)
  | k+2 => exact R5ZFullPairRank.inc true (Nat.lt_succ_self k)

theorem ordered_all (i j : ℕ) : b i < b j ↔ output i < output j := by
  rw [←image_word i,←image_word j,←compare,increasing.2.1.lt_iff_lt,image_inc.lt_iff_lt]
end R5Z.Cantor.Queries.LiftRun.Tower
