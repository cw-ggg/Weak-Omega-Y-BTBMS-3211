import R5ZBareClockScreen
/-! 每一支取该词的最小受检验史码。在原判定序中取严格开段。 -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace R5ZBareClock
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5ZFullPairRank (dst raw array stripe)
open R5ZHZYBare (A rawA)
open R5ZHZYScr (screen)
open R5ZHZYCover (Earlier history history_spec)
open Ordinal
open scoped Ordinal
noncomputable section
theorem wo : IsWellOrder domain lt := checked.wo
attribute [local instance] wo

def ticket (x : Cut) (h : R x < R (dst 0 false)) : Earlier 0 1 :=
  ⟨x.val,by rw [R5ZHZYCover.branch,R5ZFullPairRank.first];exact (R5TriProbe.compare _ _).mp h⟩

def mark (x : Cut) (h : R x < R (dst 0 false)) : domain :=
  (screen 1 0).embedding history_covers (ticket x h)

theorem mark_eq (x : Cut) (h : R x < R (dst 0 false)) : out (mark x h) = x := by
  apply Subtype.ext;apply Subtype.ext;apply R4Validity.enc_injective
  exact (decoded (mark x h)).choose_spec.2.symm.trans (R5WCode.word_eq (history_spec (ticket x h)).2)

theorem mark_cut (i : domain) (x : Cut) (h : R x < R (dst 0 false)) :
    lt i (mark x h) ↔ R (out i) < R x := by
  rw [order_iff,mark_eq]
  refine or_iff_left ?_
  rintro ⟨e,l⟩
  obtain ⟨p,a,_⟩ := ((screen 1 0).std _).mp i.property
  obtain ⟨v,t⟩ := Option.isSome_iff_exists.mp a
  have d : R5WCode.word 1 (R5WCode.check 1) i.val = R4Validity.enc (out i).val.val :=
    (decoded i).choose_spec.2
  rw [R5WCode.word_eq t,R5Series.Figure.Gate.Anchor.eq_rank e] at d
  exact l.not_ge (R5ZHZYCover.least (ticket x h) p (t.trans (congrArg some d)))

theorem before_mark (x : Cut) (h : R x < R (dst 0 false)) : R x ≤ typein lt (mark x h) := by
  induction x using (InvImage.wf R wellFounded_lt).induction with
  | h x ih =>
    apply le_of_forall_lt
    intro z l
    obtain ⟨u,rfl⟩ := R5Series.lowerAt l
    have p := (mark_cut (mark u (l.trans h)) x h).mpr (by rw [mark_eq];exact l)
    exact (ih u l (l.trans h)).trans_lt ((typein_lt_typein _).mpr p)

theorem mark_rank (x : Cut) (h : R x < R (dst 0 false)) (e : ω ^ R x = R x) :
    typein lt (mark x h) = R x := by
  refine le_antisymm ?_ (before_mark x h)
  have w : ω < R x := by
    have a := (isNormal_opow one_lt_omega0).strictMono (R5ZFan.fixed_gt e)
    rwa [opow_one,e] at a
  have m := isPrincipal_mul_omega0_opow_opow (R x)
  have a := isPrincipal_add_omega0_opow (R x)
  rw [e,e] at m
  rw [e] at a
  apply le_of_forall_lt
  intro z l
  obtain ⟨i,rfl⟩ := typein_surj lt (l.trans (typein_lt_type lt _))
  have p := (mark_cut i x h).mp ((typein_lt_typein _).mp l)
  exact (paid i).trans_lt (a (m w p) ((natCast_lt_omega0 i.val).trans w))

theorem branch_fixed (n : ℕ) : ω ^ R (A (n+1)) = R (A (n+1)) := by
  apply (R5ZFan.leaf_iff _).mp
  rw [rawA]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R5Global.Level.RawClean,R4Validity.columns,array,BTBMS.Tree.cols]
    simp [R4Validity.col_nil,stripe]
  · simp [array,stripe,R5ZFullPairRank.pair,BTBMS.Tree.cols,R5ZFan.lowRoot,BTBMS.Tree.empty]
  simp [array,R5ZFan.rootBT]

def gate (n : ℕ) := mark (A (n+1)) (R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _)

theorem cut_rank (n : ℕ) : typein lt (gate n) = R (A (n+1)) := mark_rank _ _ (branch_fixed n)

theorem gate_limit : (⨆ n, typein lt (gate n)) = checked.otp := by
  simp only [cut_rank,exact_screen]
  exact R5ZFullPairRank.sample_limit 0 false id

theorem cofinal (i : domain) : ∃ n, lt i (gate n) := by
  have h : typein lt i < checked.otp := typein_lt_type lt _
  rw [← gate_limit,Ordinal.lt_iSup_iff] at h
  obtain ⟨n,l⟩ := h
  exact ⟨n,(typein_lt_typein lt).mp l⟩
end
end R5ZBareClock
