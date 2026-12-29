import R5SeriesFive

/-! 局部双层入口的任意多次迭代。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (b rho child)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {A : Table} {K n i j : ℕ} {h : Addr}

theorem begin_attach (K : ℕ) : Attached (beginAt (K+1)) 0 2 := by
  rw [begin_eq (by omega : 1 ≤ K+1)]
  exact (y_attached (by omega : 1 ≤ K+1) _).take _

theorem wrow_attach (K n : ℕ) : Attached (board (wrow K n)) 0 2 := by
  intro g i j y t b u
  rcases lt_or_ge j 4 with r|r
  · exact ((wrow_same K n) (by omega : j < 5)).trans
      (begin_attach K y t b ((show j < 5 by omega).trans_eq (begin_n (by omega : 1 ≤ K+1)).symm))
  rw [wrow_n] at u
  exact ((repeated (K:=K) r u).last).symm.trans (begin_attach K y t (by decide : 2 ≤ 4)
    (by rw [begin_n (by omega : 1 ≤ K+1)];decide))

theorem wrow_cross (K n : ℕ) : Cross (board (wrow K n)) 2 1 :=
  fun ⦃_ _ _⦄ t v u => ⟨((wrow_attach K n (Nat.zero_le _) t v (bound u)).mp u).1,Nat.one_pos⟩

theorem wrow2 (K n : ℕ) : (board (wrow K n)).take 2 = base (K+1) := by
  rw [← begin2 (by omega : 1 ≤ K+1),← wrow_start K n,take_take _ (by decide)]

theorem rep (K n : ℕ) : Twin (beginAt (K+1)) (board (wrow K n)) 4 (4+n) :=
  repeated (by omega) (by omega)

theorem rep_peak (K n : ℕ) : (board (wrow K n)).Peak (4+n) (bare 2 0) 2 := by
  have p := begin_peak (by omega : 1 ≤ K+1)
  exact ⟨(rep K n).last.mp p.bit,fun v => p.high ((rep K n).last.mpr v)⟩

theorem rep_links (K n : ℕ) : Linked (board (wrow K n)) 2 (4+n) := by
  intro i y t
  rcases lt_or_ge i 4 with b|b
  · exact (wrow_same K n (by omega : i < 5)).mpr (begin_chain (by omega) y b)
  have p := begin_peak (by omega : 1 ≤ K+1)
  exact (repeated (K:=K) (n:=n) b (by omega)).last.mp
    (lower p.bit (Loc.of_bit (begin_link (by omega : 1 ≤ K+1))) (minG p.bit))

theorem rep_down (K n : ℕ) (l : 2 ≤ i) : (rep_peak K n).down h i (4+n) ↔ h = G ∧ i = 2 := by
  have p := begin_peak (by omega : 1 ≤ K+1)
  exact ((rep K n).down (by omega) p (rep_peak K n)).last.symm.trans (begin_seam (by omega) l)

def prev (K n : ℕ) := (board (wrow K n)).take (4+n)

theorem prev_zero (K : ℕ) : wt 2 (prev K 0) = b (K+1) := by
  rw [prev,wrow_zero];change wt 2 ((beginAt (K+1)).take 4) = _
  rw [begin4 (by omega : 1 ≤ K+1),lifted (by omega : 1 ≤ K+1)]

theorem prev_succ (K n : ℕ) : prev K (n+1) = board (wrow K n) := by
  rw [prev,show 4+(n+1) = 5+n by omega,wrow_head]

theorem rep_step (K n i : ℕ) : wt 2 (term (rep_peak K n) (i+1)) =
    wt 2 (prev K n) * ω ^ wt 2 (term (rep_peak K n) i) :=
  wt_tower (rep_peak K n) (by decide) (wrow_cross _ _) (rep_links _ _) (rep_down K n) _

theorem row_size (K n : ℕ) : (board (wrow K n)).n = 4+n+1 := by rw [wrow_n];omega

def level (K n : ℕ) : Ordinal.{0} := (epsilonAbove^[n]) (b (K+1))

theorem level_zero (K : ℕ) : level K 0 = b (K+1) := rfl

theorem level_succ (K n : ℕ) : level K (n+1) = epsilonAbove (level K n) :=
  Function.iterate_succ_apply' _ _ _

theorem level_fixed (K n : ℕ) : ω ^ level K n = level K n := by
  cases n with
  | zero => exact fixed (by omega)
  | succ n => rw [level_succ];exact epsilonAbove_fixed _

theorem level_strict (K : ℕ) : StrictMono (level K) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [level_succ];exact epsilonAbove_lt _

theorem prev_level (K n : ℕ) : wt 2 (prev K n) = level K n := by
  induction n with
  | zero => exact prev_zero K
  | succ n ih =>
    rw [prev_succ,wt_limit (rep_peak K n) (row_size K n) le_rfl,level_succ,← ih]
    apply R5TriAnchor.jump_limit _ _ _ (rep_step K n)
    · rw [ih];exact level_fixed _ _
    rw [term_zero];rfl

theorem wrow_local (K n : ℕ) : wt 2 (board (wrow K n)) = level K (n+1) := by
  rw [← prev_level,prev_succ]

theorem wrow_rank (K n : ℕ) : rho (wrow K n) = level K (n+1) := by
  rw [← core,wt_power (cross_zero _ _) (by decide : 0 < 2) (wrow_attach K n),wrow2,wrow_local]
  have v : wt 0 (base (K+1)) = b (K+1) := core _
  rw [v]
  exact R5TriAnchor.attach_fixed (fixed (by omega)) (level_fixed _ _) (level_strict K (Nat.succ_pos n))

end
end R5Series
