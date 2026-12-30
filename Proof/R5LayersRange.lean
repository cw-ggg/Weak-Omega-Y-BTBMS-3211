import R5LayersMatch

/-! 高层入口的局部秩恰等于低层末 3 的全秩。两边的每个更小局部秩同步实现。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Global.Layers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice J)
open R5Global.Exponents (Shift Twins index)
open R5Global.Exponents.Tier (changeY)
open R5Global.Power (Window)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {K : ℕ} {s t : GeneratedExpr} {o : Ordinal.{0}}

abbrev Y (K : ℕ) := rho (R5PointWeak.y (K+2))

theorem above (K : ℕ) : J K < Y K ∧ Y K < Level.root (K+1) := by
  have h := R5PointWeak.Seam.strict (t:=1) (by omega : 1 ≤ K+2) ⟨le_rfl,by omega⟩
  exact ⟨h.2.2.1.trans (h.2.2.2.1.trans_lt h.2.2.2.2.1),h.2.2.2.2.2⟩

theorem local_le (v : Slice K A) : wt 2 A ≤ wt 0 A := by
  rw [v.rank];exact (Ordinal.right_le_opow _ one_lt_omega0).trans (Ordinal.le_mul_right _ (Level.pos K))

theorem cofinal (m : 1 ≤ K+2) :
    Y K = ⨆ n, wt 2 (term (py (K+2) m) (n+1)) := by
  rw [Y,← core,wt_limit (py _ m) (y_size _) (by decide)]
  apply le_antisymm <;> apply Ordinal.iSup_le
  · intro n
    refine le_trans ?_ (Ordinal.le_iSup _ n)
    apply Maps.le (cross_zero _ _) (y_low m _) (by rw [term_n,term_n,border,border];omega)
    intro h i j _ u v
    have e : mv 0 2 = OneY.Normalization.push 0 2 := by funext i;simp [mv,OneY.Normalization.push]
    rw [e];exact (periodic (py _ m) n).carry u v
  intro n
  exact (local_le (low_slice m (n+1))).trans (Ordinal.le_iSup _ (n+1))

theorem Gate.rank (v : Gate K A) : wt 2 A = Y K := by
  rw [wt_limit v.peak v.size le_rfl,cofinal (by omega : 1 ≤ K+2)]
  exact congrArg iSup (funext fun n => (v.twins n).rank.symm)

theorem bound (K : ℕ) : Y K < J (K+1) := by
  refine (above K).2.trans ?_
  change rho (OmegaY.PTO.root (K+1+2)) < _
  rw [J,less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1+2)]
  exact .cons (.cons .nil)

theorem endpoint (K : ℕ) : ∃ t : GeneratedExpr,
    Window (K+1) t.val.val ∧ index t = Y K ∧ t.val.val = ceiling K := by
  obtain ⟨t,v,e⟩ := gate K
  exact ⟨t,Exponents.win v.slice (v.rank.trans_lt (bound _)),v.rank,e⟩

theorem below (h : Window (K+1) t.val.val) : t.val.val < ceiling K ↔ index t < Y K := by
  obtain ⟨u,a,r,d⟩ := endpoint K
  rw [← d,← less,Level.equal h a,← r]

theorem realize (l : o < Y K) : ∃ s t, Twins K (board s) (board t) ∧ index s = o := by
  obtain ⟨_,v,_⟩ := gate K
  rw [cofinal (by omega : 1 ≤ K+2)] at l
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨_,_,u,e⟩ := (v.twins n).descend h.le
  obtain ⟨s,rfl⟩ := u.one.real
  obtain ⟨t,rfl⟩ := u.two.real
  exact ⟨_,_,u,e⟩

theorem identify (a : Slice K (board s)) (b : Slice K (board t)) (h : index s = index t) : s = t := by
  apply (typein_inj OmegaY.PTO.Before).mp
  change rho s = rho t
  unfold index at h;rw [← core,← core,a.rank,b.rank,h]

theorem attach (a : Slice K (board s)) (l : index s < Y K) : ∃ t : GeneratedExpr,
    Window (K+1) t.val.val ∧ index t = index s ∧ t.val.val = changeY (K+1) s.val.val := by
  obtain ⟨u,t,v,e⟩ := realize l
  obtain rfl := identify v.one a e
  have b := Exponents.win v.two (v.rank.symm.trans_lt (l.trans (bound _)))
  exact ⟨t,b,v.rank.symm,Exponents.Tier.raw b v.words⟩

end
end R5Global.Layers
