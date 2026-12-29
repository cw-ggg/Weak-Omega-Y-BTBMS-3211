import R5SeriesWeak

/-! 局部两列高段的秩等于种子秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (child b rho)
open R5PointWeak (y)
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {K n i j : ℕ} {h : Addr}

theorem base_size (K : ℕ) : (base K).n = 2 := by rw [base,board,code_n];rfl

theorem y_head (l : 1 ≤ K) (n : ℕ) : (term (py K l) n).take 2 = base K :=
  take_eq ((term_pre _ _).trans (y_pre K)) (by rw [term_n]; exact border_ge _ _ _) (base_size _)

theorem y_old (l : 1 ≤ K) : term (py K l) 0 = base K := by
  have h := y_head l 0
  rwa [take_long (by rw [term_n])] at h

theorem y_first (l : 1 ≤ K) : Slide (base K) (term (py K l) 1) 0 2 2 := by
  have u := periodic (py K l) 0
  rw [y_old l,base_size] at u
  exact u

theorem y_high (l : 1 ≤ K) : (term (py K l) 1).Peak 3 (bare 2 K) 2 :=
  (y_first l).peak (Single.push Nat.zero_lt_one 2) (base_peak K)

theorem y_tie (l : 1 ≤ K) (n : ℕ) : Linked (term (py K l) n) 0 (term (py K l) n).n := by
  induction n with
  | zero =>
    rw [y_old l]
    intro i q u
    rw [base_size] at u
    obtain rfl : i = 1 := by omega
    exact lower (base_peak K).bit (Loc.head _ _ _) ((bare_mono _).monotone (Nat.zero_le _))
  | succ n ih =>
    intro i q z
    rcases lt_or_ge i 2 with t|t
    · obtain rfl : i = 1 := by omega
      exact ((term_pre _ _).trans (y_pre K) (Nat.lt_succ_self _)).mpr
        (lower (base_peak K).bit (Loc.head _ _ _) ((bare_mono _).monotone (Nat.zero_le _)))
    have first : term (py K l) (n+1) G 0 2 := take_bit.mpr
      ⟨t.trans_lt (z.trans_eq (term_n _ _)),((tiles _ _).start (Nat.lt_succ_self _)).mpr (py_down l).bit⟩
    rcases t.eq_or_lt with rfl|t
    · exact first
    have u : i-2 < (term (py K l) n).n := by
      rw [term_n,border,Nat.succ_mul] at z; rw [term_n,border];omega
    have b' := (periodic (py K l) n).carry u (ih (by omega) u)
    have eq : push 0 (2-0) (i-2) = i := by rw [push_right (Nat.zero_le _)];omega
    rw [eq] at b'
    exact Table.trans first b' (Addr.tip_left _ (by decide : 0 < 2) _ _).le

theorem y_attached (l : 1 ≤ K) (n : ℕ) : Attached (term (py K l) n) 0 2 := by
  intro h i j r t u v
  cases n with
  | zero => rw [y_old l,base_size] at v;omega
  | succ n =>
    refine ⟨fun b => (py_bits l).mp (first_link _ u t b r),?_⟩
    rintro ⟨rfl,rfl⟩
    exact y_tie l _ (by omega) v

theorem y_low (l : 1 ≤ K) (n : ℕ) : Cross (term (py K l) n) 2 1 :=
  fun ⦃_ _ _⦄ t u v => ⟨((y_attached l n (Nat.zero_le _) t u (bound v)).mp v).1,Nat.one_pos⟩

theorem lifted_lower (l : 1 ≤ K) : b K ≤ wt 2 (term (py K l) 1) := by
  change rho (OmegaY.PTO.root K) ≤ _
  rw [← core]
  apply Maps.le (cross_zero (base K) _) (y_low l _) (by rw [base_size,term_n])
  intro h i j v u w
  rw [base_size] at u
  have eq : mv 0 2 = push 0 2 := by funext i; simp [mv,push]
  rw [eq]; exact (y_first l).carry u w

theorem lifted (l : 1 ≤ K) : wt 2 (term (py K l) 1) = b K := by
  refine le_antisymm ?_ (lifted_lower l)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have c := y_low l 1
  have c' : Cross (term (py (k+1) l) 1) 2 2 :=
    fun ⦃_ _ _⦄ u v z => ⟨(c u v z).1,by decide⟩
  have p := y_high l
  rw [wt_limit p (by rw [term_n]) le_rfl]
  apply Ordinal.iSup_le
  intro n
  refine (diag_transfer (base_peak (k+1)) (n+2) ?_ (c'.next p le_rfl n)
    (fun l v => diag_top p v l)).trans ?_
  · rw [term_n,border];simp; omega
  have u := Table.step_lt (term_step (base_peak (k+1)) (base_size _) (Nat.zero_le _) (n+2)).goes
  rw [← wt_all (base _)] at u
  exact u.le.trans_eq (core _)

end
end R5Series
