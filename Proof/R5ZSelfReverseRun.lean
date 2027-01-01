import R5ZSelfReverseBarrier
/-! 整个普通区间与右端点各自的相邻峰判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReverse
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5ZSelfRank (src dst Local shortBound)
open R5ZSelfPeak (strong row calibration)
open R5ZSelfWindow (Run part runIff partCut)
open R5Series.Figure.Gate (root_positive)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {k n : ℕ} {x : Cut} {s : GeneratedExpr}

theorem exists_local (l : R (slim (k+4)) ≤ R x) (h : R x ≤ R (gate (k+4))) : ∃! t, Local x t :=
  R5ZChain.RankBridge.window (((zero_lt_one.trans (R5ZSelfWindow.one (k+3))).trans
    (lower (k+3))).trans_le l) (h.trans_lt ((short _).trans shortBound))

theorem match_run (l : R (slim (k+4)) ≤ R x) (a : Local x s) : Run s k ↔ R x < rho src := by
  have p := (isNormal_mul_right (root_positive 0)).strictMono
  rw [←runIff,partCut,part,calibration,a.1.1.info.2,R5ZSelfWindow.value,
    p.le_iff_le,p.lt_iff_lt,and_iff_right ((squeezed (k+1)).trans (l.trans (right_le_opow _ one_lt_omega0)))]
  exact ⟨fun h => (right_le_opow _ one_lt_omega0).trans_lt h,
    fun h => ((opow_lt_opow_iff_right one_lt_omega0).mpr h).trans_eq R5ZSelfRank.limits.1.2.1⟩

theorem endpoint (h : Local (gate (k+4)) s) : Run s k ↔ ∃ m, Routes (k+4) (row m) := by
  rw [match_run (space (k+4)).le h,below_source]

def Entire (k : ℕ) := ∀ ⦃x s⦄, Ext (k+4) x → Local x s → Run s k

theorem interior : Entire k ↔ Routes (k+4) strong := by
  rw [routes_iff,R5ZSelfPeak.value]
  constructor
  · intro e
    by_contra! b
    let u := R5WEquality.iso src
    have y : R u = rho src := R5HighIntegrate.rank _ _
    obtain ⟨v,p,q⟩ := place (interval.mpr ⟨le_rfl,space (k+4)⟩) u (y.trans_lt b)
    obtain ⟨s,h,_⟩ := exists_local (interval.mp p).1 (interval.mp p).2.le
    have l := (match_run (interval.mp p).1 h).mp (e p h)
    rw [q,y] at l
    exact l.not_ge (self_le_add_left _ _)
  intro l x s p h
  exact (match_run (interval.mp p).1 h).mpr ((interval.mp p).2.trans_le l)

theorem boundary (h : Local (gate (k+4)) s) : Entire k ∧ ¬ Run s k ↔ s.val.val = R5ZSelfRank.marker := by
  rw [interior,routes_iff,R5ZSelfPeak.value,match_run (space (k+4)).le h,not_lt,
    ←le_antisymm_iff,eq_comm, (R5ZSelfRank.marker_iff h (fixed _)).2.1,eq_comm]

theorem ordinary (h : Routes (k+5) strong) : Run (R5ZSelfWindow.read (k+4)) k := by
  apply (match_run _ (R5ZSelfWindow.localRead (k+4))).mpr
  · have p := force h
    rw [R5ZSelfPeak.value] at p
    exact ((lower (k+4)).trans (space _)).trans_le p
  exact ((space _).trans (upper _)).le

theorem obstruct (h : Run (R5ZSelfWindow.read (k+4)) k) : ∃ m, k+1 < m ∧ Routes (k+4) (row m) := by
  have d := (match_run ((space _).trans (upper _)).le (R5ZSelfWindow.localRead (k+4))).mp h
  obtain ⟨m,v⟩ := below_source.mp ((upper _).trans d)
  exact ⟨m,by have := width v;omega,v⟩
end
end R5ZSelfReverse
