import R5ZLetterStep

/-! 将每个原生种子的列直接移到第二个根，得到共尾强词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OneY.Normalization (push)
open OmegaY.PTO (b root)
variable {A : Table}

theorem short_valid (w : A.n ≤ 3) : Failure.Local A 1 := by
  intro r d j v h
  have := h.bound_end
  have := h.start
  have := h.width
  omega

theorem start_move (K : ℕ) : ∃ A, Moved (base K) (base 0) A 0 1 1 := by
  have a : Anchor (base K) (base 0) 0 1 := by
    refine ⟨fun ⦃_ _ _⦄ l => (Nat.not_lt_zero _ l).elim,
      fun ⦃_ _⦄ l => (Nat.not_lt_zero _ l).elim,?_⟩
    intro i _ y
    refine ⟨column_eq (fun h j => ?_),.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y.left))⟩
    exact ⟨fun z => (Nat.not_lt_zero _ (lt z)).elim,fun z => (Nat.not_lt_zero _ (lt z)).elim⟩
  exact move_last a.start Nat.one_pos

theorem moved_domain {K : ℕ} (v : Moved (base K) (base 0) A 0 1 1) : Domain A := by
  have o := v.ordered (code_order _) (code_order _)
  have w : A.n = 3 := v.width
  have p : A.Peak 2 (bare 1 K) 1 := v.slide.peak (Single.push Nat.one_pos 1) (base_peak K)
  have z : A G 0 1 := (v.pre (by decide : 1 < 2)).mpr (base_peak 0).bit
  have b : G < bare 1 K := Addr.tip_left _ Nat.one_pos _ _
  refine ⟨o,by omega,?_,?_,short_valid w.le⟩
  · intro g i j _ y q u
    obtain rfl : i = 0 := by omega
    have t : A g 0 j ↔ A g 0 1 := by
      rcases q.eq_or_lt with rfl|l
      · rfl
      obtain rfl : j = 2 := by omega
      refine ⟨fun f => ?_,fun f => ?_⟩
      · by_contra e
        obtain ⟨_,_,l₁,l₂,_⟩ := o (by decide : 1 < 2) Nat.one_pos f e
        omega
      have e := ((base_peak 0).high ((v.pre (by decide : 1 < 2)).mp f)).1
      exact (branch p.bit Nat.one_pos (e.trans b.le)).mpr f
    rw [t]
    exact ⟨fun f => ⟨((base_peak 0).high ((v.pre (by decide : 1 < 2)).mp f)).1.antisymm (minG f),rfl⟩,
      fun f => f.1.symm ▸ z⟩
  intro j y t
  obtain rfl : j = 2 := by omega
  exact ⟨_,_,p.bit,le_rfl,.inr b⟩

theorem seed_lower {K : ℕ} (v : Moved (base K) (base 0) A 0 1 1) : b K ≤ wt 1 A := by
  change OmegaY.PTO.rho (root K) ≤ _
  rw [← core]
  apply Maps.le (cross_zero (base K) _) (moved_domain v).cross (by rw [base_size,v.width])
  intro h i j _ u w
  rw [base_size] at u
  have e : mv 0 1 = push 0 1 := by funext i;simp [mv,push]
  rw [e];exact v.slide.carry u w

theorem cofinal (s : OmegaY.Expansion.Dynamics.Expr) : ∃ A, Domain A ∧ rank s < wt 1 A := by
  have b := below_type s
  rw [OmegaY.PTO.omegaType_eq,Ordinal.lt_iSup_iff] at b
  obtain ⟨k,q⟩ := b
  obtain ⟨A,v⟩ := start_move (k+1)
  exact ⟨A,moved_domain v,q.trans_le (seed_lower v)⟩
end R5Z.Letter
