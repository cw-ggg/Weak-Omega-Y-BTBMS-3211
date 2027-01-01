import R5ZBareScheduleBranch
/-! 不论哪条历史，在 Y 这道界线以下均可插入。
实际孩子各自能启动时，只有一个可能的统一首宽障碍。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZBareSchedule
open R5ZBareClock Ordinal
open R5WReselectReview (Cut)
open R5ZHZYBare (A)
open R5ZFullPairRank (dst y)
noncomputable section
attribute [local instance] wo
variable {x : Cut} {i : domain} {m : ℕ}
local notation "ρ" => R5TriProbe.R

theorem history_lower (i : domain) : ρ (out i) ≤ typein lt i := by
  apply (before_mark _ (out_lt i)).trans
  rw [←not_lt,typein_lt_typein,mark_cut]
  exact lt_irrefl _

theorem history_upper {α : Ordinal.{0}} (e : ω ^ α = α) (l : ρ (out i) < α) : typein lt i < α := by
  have w := (isNormal_opow one_lt_omega0).strictMono (R5ZFan.fixed_gt e)
  rw [opow_one,e] at w
  have m := isPrincipal_mul_omega0_opow_opow α
  have a := isPrincipal_add_omega0_opow α
  rw [e,e] at m
  rw [e] at a
  exact (paid i).trans_lt (a (m w l) ((natCast_lt_omega0 _).trans w))

theorem exact_history (i : domain) : (∃ m, Nonempty (Insert i m)) ↔ ρ (out i) < Y := by
  rw [exact_insert]
  exact ⟨fun p => (history_lower i).trans_lt p,history_upper fixed⟩

def Fits (x : Cut) (m : ℕ) := ∃ i, out i = x ∧ Nonempty (Insert i m)

theorem Fits.bound (h : Fits x m) : ρ x ≤ clock (m+1) := by
  obtain ⟨i,rfl,⟨t⟩⟩ := h
  exact (history_lower i).trans t.cost

theorem Fits.lt (h : Fits x m) : ρ x < Y := h.bound.trans_lt (clock_lt _)

theorem full_lower (n : ℕ) : OmegaY.PTO.rho (y false n) < ρ (dst 0 false) := by
  have l := R5ZHZYBare.gap n
  exact (l.1.trans l.2).trans (R5PointAnchor.smaller (R5ZFullPairRank.live 0 false).ne _)

theorem from_branch {n : ℕ} (h : ρ x < OmegaY.PTO.rho (y false n)) : Fits x (n+4) := by
  have l := h.trans (full_lower _)
  refine ⟨mark x l,mark_eq _ _,insertions (m:=n+2) ?_⟩
  apply lt_of_lt_of_le _ (lower_bound n)
  exact history_upper (fixed_branch n) (by rw [mark_eq];exact h)

theorem exact_fit : (∃ m, Fits x m) ↔ ρ x < Y := by
  refine ⟨fun ⟨_,h⟩ => h.lt,?_⟩
  rw [Y,←(R5ZFullPairRank.steps false).2,Ordinal.lt_iSup_iff]
  rintro ⟨n,h⟩
  exact ⟨_,from_branch h⟩

/-- 在每一正支开段内，有同弱支秩的实际 ε 叶，其最小可用首宽有双向线性约束。 -/
theorem witness (n : ℕ) : ∃ x : Cut, ρ x = OmegaY.PTO.rho (y false n) ∧
    ρ x < ρ (A (n+1)) ∧ R5ZFan.leaf x.val.val ∧ Fits x (n+5) ∧ ∀ m, Fits x m → n < 2*m+5 := by
  have p := (R5ZHZYBare.gap n).1.trans (R5ZHZYBare.gap n).2
  obtain ⟨x,h⟩ := R5Series.lowerAt p
  have s := (R5ZFullPairRank.steps false).1
  refine ⟨x,h,h.trans_lt p,(R5ZFan.leaf_iff x).mpr (by rw [h];exact fixed_branch _),
    from_branch (n:=n+1) (h.trans_lt (s (Nat.lt_succ_self n))),?_⟩
  intro m a
  rw [show 2*m+5 = 2*(m+1)+3 by omega]
  exact s.lt_iff_lt.mp (h.symm.trans_le a.bound |>.trans_lt (upper _))
end
end R5ZBareSchedule
