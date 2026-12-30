import R5GlobalPowerWord

/-! 对整个高位区间中的每个加法主项实现指数提升。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Global.Power
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho b)
open R5PointWeak.Seam (entry)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr}

def low (K : ℕ) := [1,K+4]
def high (K : ℕ) := [1,K+4,2,K+6,4]
def Window (K : ℕ) (s : List ℕ) := Atom s ∧ low K ≤ s ∧ s < high K

theorem test : Window K s.val.val ↔ Atom s.val.val ∧ b (K+2) ≤ rho s ∧ rho s < rho (entry (K+2)) := by
  have t := R5Global.le (OmegaY.PTO.root (K+2)) s
  have y := less s (entry (K+2))
  rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)] at y
  exact and_congr_right (fun _ => and_congr t.symm y.symm)

theorem logarithm {a : Ordinal.{0}} (p : 0 < a) (q : IsPrincipal (· + ·) a) :
    ω ^ log ω a = a := by
  apply (opow_log_le_self _ p.ne').eq_of_not_lt
  intro l
  have k := lt_opow_succ_log_self one_lt_omega0 a
  rw [opow_succ] at k
  exact k.not_ge (Ordinary.principal_le l q)

theorem span (w : Window K s.val.val) : ∃ t, Span K (board s) (board t) := by
  obtain ⟨a,l,u⟩ := test.mp w
  obtain ⟨p,q⟩ := (atom_iff _).mp a
  have f := logarithm p q
  let k : 1 ≤ K+2 := by omega
  have i : b (K+2) ≤ log ω (rho s) :=
    (opow_le_iff_le_log one_lt_omega0 p.ne').mp ((fixed k).trans_le l)
  let o := log ω (rho s) - b (K+2)
  have bound : o < ⨆ n, R5PointWeak.z (K+4) n := by
    rw [R5TriAnchor.jump_limit (fixed k) _ (z0 (K+2)) (z_next (K+2)),← entry_rank k]
    exact ((sub_le_self _ _).trans (log_le_self _ _)).trans_lt u
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp bound
  rw [← local_value k n] at h
  obtain ⟨A,B,v,m⟩ := (Span.seed K n).descend h.le
  obtain ⟨y,rfl⟩ := v.real
  obtain ⟨t,rfl⟩ := v.image
  have r : rho y = rho s := by
    have z : wt 0 (R5Series.base (K+2)) = b (K+2) := R5Series.core _
    rw [← R5Series.core y,wt_power (cross_zero _ _) (by decide : 0 < 2) v.fromA,v.base,z,m]
    exact (congrArg (fun a => a * ω ^ o) (fixed k).symm).trans
      ((opow_add _ _ _).symm.trans (by rw [show b (K+2)+o = _ from Ordinal.add_sub_cancel_of_le i,f]))
  obtain rfl := (typein_inj OmegaY.PTO.Before).mp r
  exact ⟨_,v⟩

theorem weak (w : Window K s.val.val) : ∃ t : GeneratedExpr,
    t.val.val = liftY s.val.val ∧ rho t = b (K+2) * ω ^ rho s := by
  obtain ⟨t,v⟩ := span w
  exact ⟨_,word v,by rw [← R5Series.core,← R5Series.core,v.rank]⟩

theorem tier (w : Window K s.val.val) : s.val.val[1]?.getD 0 - 4 = K := by
  obtain ⟨_,v⟩ := span w
  rw [← List.getElem?_take_of_lt (by decide : 1 < 2),(header v).2];simp

end R5Global.Power
