import R5ZBareReversePrefix
/-! 反向的逐步判据和失败时必有的三列障碍。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open R5ZHZYBare (Q)
open R5ZFullPairRank (dst target live)
open R5ZYLiftPosition (point)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OneY.Normalization (Table)
noncomputable section
variable {n : ℕ} {A : Table}

def Starts (n : ℕ) (A : Table) : Prop := Two A ∧ ∃ (t : Track n) (z : Cut), t.holds (slot n) A z

theorem exists_start (n : ℕ) : ∃ A, Starts n A := by
  obtain ⟨s,_,a,_,h⟩ := available n
  exact ⟨_,a,reference n,_,h⟩

theorem width_fork (h : Starts n A) (w : A.n ≤ n+2) : Fork A := by
  obtain ⟨t,z,s⟩ := h.2
  exact (fork_iff h.1).mpr (le_of_not_gt fun l => w.not_gt (t.width s (single_iff.mpr l)))

theorem local_gap (n : ℕ) : (∃ A, Starts n A ∧ ¬ Fork A) ↔
    R (slot n) < OmegaY.PTO.rho (point false) := by
  constructor
  · rintro ⟨A,h,u⟩
    obtain ⟨t,z,s⟩ := h.2
    exact (t.force s).trans_lt (lt_of_not_ge fun l => u ((fork_iff h.1).mpr l))
  intro h
  obtain ⟨s,_,a,e,f⟩ := available n
  exact ⟨_,⟨a,reference n,_,f⟩,fun g => (e.trans_lt h).not_ge ((fork_iff a).mp g)⟩

theorem late_forks (bad : ¬ R5Translator.EqualRank [1,3,9] (target 0 false)) :
    ∃ i, ∀ n ≥ i, ∀ A, Starts n A → Fork A := by
  have h := lt_of_not_ge (fun a => bad (R5ZHZYMountain.Joint.remaining_bare.mpr a))
  rw [R5PointAnchor.rank_limit (live 0 false)] at h
  obtain ⟨i,p⟩ := Ordinal.lt_iSup_iff.mp h
  refine ⟨i,?_⟩
  intro n l A s
  have f : R (R5ZHZYBare.A i) ≤ R (R5ZHZYBare.A n) :=
    (R5PointAnchor.increasing (live 0 false)).monotone l
  by_contra u
  exact ((local_gap n).mp ⟨A,s,u⟩).not_ge
    ((p.trans_le f).trans ((R5ZHZYBare.left n).trans (space n))).le

theorem equality (h : ∀ i, ∃ n ≥ i, ∃ A, Starts n A ∧ ¬ Fork A) :
    R5Translator.EqualRank [1,3,9] (target 0 false) := by
  by_contra b
  obtain ⟨i,l⟩ := late_forks b
  obtain ⟨n,m,A,a,d⟩ := h i
  exact d (l n m A a)
end

open OneY.Normalization (rank code)
open OneY.Numeric (Generated)

variable {n : ℕ}

theorem identify {x : Cut} (e : Extends n x) :
    ∃! s : ZeroY.Expr, Generated s ∧ rank s = R x := by
  have l := (ext_iff.mp e).2.trans ((upper n).trans ((R5ZHZYBare.right n).trans
    (R5PointAnchor.smaller (live 0 false).ne _)))
  have h := l.trans ((R5ZFullPairRank.between 0).2.1.trans_eq integer)
  obtain ⟨s,p,f⟩ := OneY.Normalization.rank_interval _ _ h.le
  have g : Generated s := ⟨3,p⟩
  exact ⟨s,⟨g,f⟩,fun _ a => OneY.Normalization.generated_unique a.1 g (a.2.trans f.symm)⟩

theorem necessary_prefix (eq : R5Translator.EqualRank [1,3,9] (target 0 false))
    {x : Cut} (e : Extends n x) (l : R (Q n) < R x) {s : ZeroY.Expr} (g : Generated s)
    (f : rank s = R x) : R5ZFullPairRank.Copy.series false n <+: s.values ∧
      R5ZFullPairRank.Copy.series false n ≠ s.values := by
  have h := (ext_iff.mp e).2.trans ((upper n).trans ((R5ZHZYBare.right n).trans
    (R5PointAnchor.smaller (live 0 false).ne _)))
  exact good_prefix g (((R5ZHZYBare.squeeze n).trans_lt l).trans_eq f.symm)
    ((f.trans_lt h).trans_le (R5ZHZYMountain.Joint.remaining_bare.mp eq))

theorem late_first (bad : ¬ R5Translator.EqualRank [1,3,9] (target 0 false)) :
    ∃ i, ∀ n ≥ i, ∀ x, Extends n x → ∀ s, Generated s → rank s = R x →
      FirstFork s ∧ [1,3,9] <+: s.values ∧ [1,3,9] ≠ s.values := by
  have h := lt_of_not_ge (fun a => bad (R5ZHZYMountain.Joint.remaining_bare.mpr a))
  rw [R5PointAnchor.rank_limit (live 0 false)] at h
  obtain ⟨i,p⟩ := Ordinal.lt_iSup_iff.mp h
  refine ⟨i,?_⟩
  intro n l x e s g f
  have m : R (R5ZHZYBare.A i) ≤ R (R5ZHZYBare.A n) :=
    (R5PointAnchor.increasing (live 0 false)).monotone l
  have lower := (((p.trans_le m).trans (R5ZHZYBare.left n)).trans_le
    (ext_iff.mp e).1).trans_eq f.symm
  have u := (ext_iff.mp e).2.trans ((upper n).trans ((R5ZHZYBare.right n).trans
    (R5PointAnchor.smaller (live 0 false).ne _)))
  have hi := (f.trans_lt u).trans ((R5ZFullPairRank.between 0).2.1.trans_eq integer)
  have pref := bad_prefix g lower.le hi
  refine ⟨first_of_prefix pref,pref,?_⟩
  intro he
  have z : R5ZFullPairRank.Copy.w false = s := ZeroY.Expr.ext he
  rw [←nine_rank,Table.code_rank,z] at lower
  exact lower.false
end R5ZBareReverse
