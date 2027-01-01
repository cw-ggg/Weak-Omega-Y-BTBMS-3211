import R5ZBareClockFibre
import R5ZCantorLiftTowerExact
import R5ZHZYBarePhysical
/-! 裸尾的同一条实际筛选序。最小历史保证覆盖，任意重复历史按原码消歧。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZBareClock
open OmegaY.PTO.Gap hiding dst
open Thin Reduct
open OneY.PairPTO.ACA Second
open R5ZFullPairRank (dst target raw)
open R5ZHZYScr (screen)
open R5ZHZYCover (Earlier history history_spec full)
open R5WCode
open R5TriProbe (R)
open R5WReselectReview (Cut)
open Ordinal
open scoped Ordinal
noncomputable section

abbrev checked := (screen 1 0).order
abbrev domain := {i // Descent.inside standard checked.dom i}
abbrev lt := R5ZFullPairRank.Height.relation checked

/-- 对整数点证明中的原始反例排除定理取指定屏检。 -/
theorem proved (k b : ℕ) : Bare.proves (Bare.plus (k+2)) (screen (k+1) b).order := by
  apply (screen (k+1) b).proves
  intro X W M g names
  letI := Canonical.numOrder M.toHeadData
  rintro ⟨z,r,d,t,h,mix,col,p⟩
  exact R5ZTowerChallenge.Challenge.impossible
    (@R5ZTowerChallenge.Challenge.mk k b X W M g names z r h mix d t col p)

theorem history_covers (x : Earlier 0 1) : (screen 1 0).keep (Encodable.encode (R4Validity.enc x.val.val)) := by
  rw [R5ZHZYScr.keep,R5ZHZYBare.physical_iff x.val.property,←raw,←R5ZFullPairRank.first]
  exact x.property

theorem lower_screen : R (dst 0 false) ≤ checked.otp := by
  rw [←R5ZFullPairRank.first]
  exact (screen 1 0).rank history_covers

theorem decoded (i : domain) : ∃ x : Cut, R x < R (dst 0 false) ∧
    word 1 (check 1) i.val = R4Validity.enc x.val.val := by
  obtain ⟨_,p,h⟩ := ((screen 1 0).std _).mp i.property
  obtain ⟨w,t⟩ := Option.isSome_iff_exists.mp p
  obtain ⟨e,s,rfl⟩ := (R4Validity.generated_iff _).mp (generated t)
  rw [physical,word_eq t,R5ZHZYScr.keep,R5ZHZYBare.physical_iff s,←raw] at h
  exact ⟨⟨⟨e,s⟩,h.trans (dst 0 false).property⟩,(R5TriProbe.compare _ _).mpr h,word_eq t⟩

def out (i : domain) := (decoded i).choose

theorem out_lt (i : domain) : R (out i) < R (dst 0 false) := (decoded i).choose_spec.1

theorem order_iff (i j : domain) : lt i j ↔ R (out i) < R (out j) ∨
    R (out i) = R (out j) ∧ i.val < j.val := by
  refine (full.spec.rel i.val j.val).trans ?_
  have e : R4Validity.enc (out i).val.val = R4Validity.enc (out j).val.val ↔
      R (out i) = R (out j) := by
    constructor
    · exact fun h => congrArg R (Subtype.ext (Subtype.ext (R4Validity.enc_injective h)))
    intro h
    have eq := R5Series.Figure.Gate.Anchor.eq_rank h
    rw [eq]
  rw [earlier,(decoded i).choose_spec.2,(decoded j).choose_spec.2,R4Validity.lt_iff]
  exact or_congr (R5TriProbe.compare _ _).symm (and_congr_left' e)

def payHistory (i : domain) := ω * R (out i) + i.val

theorem ceiling (i : domain) {a : Ordinal.{0}} (h : R (out i) < a) : payHistory i < ω * a := by
  unfold payHistory
  apply lt_of_lt_of_le (add_lt_add_right (natCast_lt_omega0 i.val) _)
  rw [← Ordinal.mul_succ]
  exact mul_le_mul_right (Order.succ_le_of_lt h) _

theorem earlier_pay (i j : domain) (p : lt i j) : payHistory i < payHistory j := by
  rcases (order_iff i j).mp p with l|⟨e,l⟩
  · exact (ceiling _ l).trans_le (self_le_add_right _ _)
  unfold payHistory
  rw [e];exact add_lt_add_right (Nat.cast_lt.mpr l) _

theorem paid (i : domain) : letI : IsWellOrder _ lt := checked.wo; typein lt i ≤ payHistory i := by
  letI : IsWellOrder _ lt := checked.wo
  induction i using (IsWellFounded.wf (r:=lt)).induction with
  | h i ih =>
    apply le_of_forall_lt
    intro z l
    obtain ⟨j,rfl⟩ := typein_surj lt (l.trans (typein_lt_type lt i))
    have h := (typein_lt_typein lt).mp l
    exact (ih j h).trans_lt (earlier_pay j i h)

theorem exact_screen : checked.otp = R (dst 0 false) := by
  letI : IsWellOrder _ lt := checked.wo
  refine le_antisymm ?_ lower_screen
  apply le_of_forall_lt
  intro z l
  obtain ⟨i,rfl⟩ := typein_surj lt l
  have e := (R5ZFan.leaf_iff (dst 0 false)).mp (by rw [raw];exact R5ZFullPairRank.leaf _ _)
  have w : ω < R (dst 0 false) := by
    have a := (isNormal_opow one_lt_omega0).strictMono (R5ZFan.fixed_gt e)
    rwa [opow_one,e] at a
  have m := isPrincipal_mul_omega0_opow_opow (R (dst 0 false))
  have a := isPrincipal_add_omega0_opow (R (dst 0 false))
  rw [e,e] at m
  rw [e] at a
  exact (paid i).trans_lt (a (m w (out_lt i)) ((natCast_lt_omega0 i.val).trans w))

end
end R5ZBareClock
