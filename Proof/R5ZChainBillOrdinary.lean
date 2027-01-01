import R5ZChainBillUniform

/-! 普通 D 的装入函数也有正规延拓和确定的首个不动点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open R5ZChain.HZY
open R5PointAnchor (code child Live)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open Ordinal
noncomputable section
variable {x : Cut} {α β : Ordinal.{0}}

open scoped Classical in
def loadD (α : Ordinal.{0}) : Ordinal.{0} :=
  if u : α < R D then R (Height.insert (Height.obtain_rank u).choose
    ((Height.obtain_rank u).choose_spec.trans_lt u)) else α

theorem loaded (h : R x < R D) : loadD (R x) = R (Height.insert x h) := by
  rw [loadD,dif_pos h]
  exact congrArg R (by apply R5PointAnchor.code_inj;rw [Height.picture,Height.picture,
    Height.ordinal_eq (Height.obtain_rank h).choose_spec])

theorem endD (l : R D ≤ α) : loadD α = α := by rw [loadD,dif_neg l.not_gt]

theorem strictD : StrictMono loadD := by
  intro α β w
  rcases lt_or_ge α (R D) with u|u
  · obtain ⟨x,rfl⟩ := Height.obtain_rank u
    rw [loaded u]
    rcases lt_or_ge β (R D) with v|v
    · obtain ⟨y,rfl⟩ := Height.obtain_rank v
      rw [loaded v];exact (Height.compare u v).mpr w
    rw [endD v];exact (Height.below_D u).trans_le v
  rw [endD u,endD (u.trans w.le)];exact w

theorem live_of_limit (h : Order.IsSuccLimit (R x)) : Live (code x) := by
  cases w : code x with
  | nil => exact ((Ordinal.isSuccLimit_iff.mp h).1 (R5PointAnchor.rank_nil w)).elim
  | snoc b c =>
    cases c with
    | nil =>
      have e := R5PointAnchor.rank_last w
      exact ((h.succ_lt ((Order.lt_succ _).trans_eq e.symm)).ne e.symm).elim
    | snoc => exact ⟨_,_,_,_,rfl⟩

theorem normalD : Order.IsNormal loadD := by
  refine ⟨strictD,?_⟩
  intro α l b ub
  rcases lt_or_ge α (R D) with h|h
  · obtain ⟨x,rfl⟩ := Height.obtain_rank h
    have m := live_of_limit l
    rw [loaded h,Height.continuous h m]
    exact Ordinal.iSup_le fun n => ub ⟨_,R5PointAnchor.smaller m.ne n,loaded _⟩
  rw [endD h];apply le_of_forall_lt;intro δ u
  have y : loadD (Order.succ δ) ≤ b := ub ⟨_,l.succ_lt u,rfl⟩
  exact ((strictD.id_le δ).trans_lt (strictD (Order.lt_succ _))).trans_le y

theorem orbitD (i : ℕ) : loadD^[i+1] 0 = R (child D i) := by
  induction i with
  | zero =>
    change loadD 0 = _
    obtain ⟨x,e⟩ := Height.obtain_rank (zero_le.trans_lt (R5PointAnchor.smaller Height.active.ne 0))
    have h := e.trans_lt (zero_le.trans_lt (R5PointAnchor.smaller Height.active.ne 0))
    rw [← e,loaded h,Height.bottom h e]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,loaded (R5PointAnchor.smaller Height.active.ne _),Height.indexed]

theorem fixedD : R D = Ordinal.nfp loadD 0 := by
  refine le_antisymm ?_ (Ordinal.nfp_le_fp strictD.monotone zero_le (endD le_rfl).le)
  by_contra! h
  obtain ⟨x,e⟩ := Height.obtain_rank h
  rw [← e] at h
  have y := Ordinal.nfp_fp normalD 0
  rw [← e,loaded h] at y
  exact (Height.strict h).ne y.symm
end
end R5ZChainBill
