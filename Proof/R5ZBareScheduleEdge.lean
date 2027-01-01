import R5ZBareScheduleRestrict
/-! 可插入的实际森林恰构成 139 的开初段。普通原生的唯一可能障碍
是逐个孩子都能插入但所需首宽最终越过每个给定上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZBareSchedule
open R5ZBareClock Ordinal
open R5PointAnchor (child Live code)
open R5WReselectReview (Cut)
open R5ZFullPairRank (dst)
noncomputable section
variable {x : Cut} {n m : ℕ}
local notation "ρ" => R5TriProbe.R

theorem leaf_live (e : R5ZFan.leaf x.val.val) : Live (code x) := by
  have clean := ((R5ZFan.strong_raw _).mp e.1).1.2
  cases h : code x with
  | nil =>
    have k := R5ZFan.fixed_gt ((R5ZFan.leaf_iff _).mp e)
    rw [R5PointAnchor.rank_nil h] at k;exact (k.not_ge bot_le).elim
  | snoc b c =>
    cases c with
    | snoc c v t => exact ⟨b,c,v,t,rfl⟩
    | nil =>
      cases b with
      | nil =>
        exact (e.2 (R4Validity.enc_injective (h.trans (by rw [R5ZFan.rootBT,R4Validity.enc_node];rfl)))).elim
      | snoc b d =>
        rw [h,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.append_assoc,
          List.singleton_append] at clean
        cases t : b.columns with
        | nil => rw [t,List.nil_append,List.tail_cons] at clean;exact (clean List.mem_cons_self).elim
        | cons _ _ => rw [t,List.cons_append,List.tail_cons] at clean;exact (clean (by simp)).elim

def Escape (x : Cut) :=
  Live (code x) ∧ (∀ k, ∃ m, Fits (child x k) m) ∧ ∀ m, ∃ K, ∀ k ≥ K, ¬ Fits (child x k) m

theorem escape_iff : Escape x ↔ ρ x = Y := by
  constructor
  · rintro ⟨live,h,d⟩
    apply le_antisymm
    · apply le_of_not_gt;intro t
      obtain ⟨k,p⟩ := R5PointAnchor.cofinal t
      exact p.not_gt (exact_fit.mp (h k))
    apply le_of_not_gt;intro l
    obtain ⟨m,p⟩ := exact_fit.mpr l
    obtain ⟨K,r⟩ := d m
    exact r K le_rfl (same_width p live.ne K)
  · intro t
    have e : R5ZFan.leaf x.val.val := (R5ZFan.leaf_iff _).mpr (by rw [t];exact fixed)
    have live := leaf_live e
    refine ⟨live,fun k => exact_fit.mpr ((R5PointAnchor.smaller live.ne k).trans_eq t),?_⟩
    intro m
    have l := (clock_lt (m+1)).trans_eq t.symm
    rw [R5PointAnchor.rank_limit live,Ordinal.lt_iSup_iff] at l
    obtain ⟨K,h⟩ := l
    exact ⟨K,fun k p f => f.bound.not_gt (h.trans_le ((R5PointAnchor.increasing live).monotone p))⟩
end
end R5ZBareSchedule
