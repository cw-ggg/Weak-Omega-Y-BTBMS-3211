import R5SeriesReadB

/-! 无秩搜索的直接双向程序，含全输入精确成功条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Program
open OmegaY.PTO (Before rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)

def toOrdinary (s : List ℕ) : Option BTBMS.Forest :=
  let a := readY s
  if weak a = s then some (ordinary a) else none

def toWeak (t : BTBMS.Forest) : Option (List ℕ) :=
  let a := readB t
  if ordinary a = t then some (weak a) else none

theorem yb (a : Key) : toOrdinary (weak a) = some (ordinary a) := by
  simp [toOrdinary,readY_val]

theorem by_ (a : Key) : toWeak (ordinary a) = some (weak a) := by simp [toWeak,readB_val]

theorem graph (s : List ℕ) (t : BTBMS.Forest) : toOrdinary s = some t ↔
    ∃ a, s = weak a ∧ t = ordinary a := by
  constructor
  · unfold toOrdinary;dsimp;split
    · next e => exact fun h => ⟨readY s,e.symm,(Option.some.inj h).symm⟩
    simp
  rintro ⟨a,rfl,rfl⟩
  exact yb a

theorem inverse (s : List ℕ) (t : BTBMS.Forest) : toOrdinary s = some t ↔ toWeak t = some s := by
  rw [graph]
  constructor
  · rintro ⟨a,rfl,rfl⟩;exact by_ a
  unfold toWeak;dsimp;split
  · next e => exact fun h => ⟨readB t,(Option.some.inj h).symm,e.symm⟩
  simp

theorem translated (s : List ℕ) (t : BTBMS.Forest) (h : toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ y : Cut, x.val.val = s ∧ y.val.val = t ∧ rho x = R y ∧
      ∀ f : Before ≃r below, f x = y ∧ f.symm y = x := by
  obtain ⟨a,rfl,rfl⟩ := (graph s t).mp h
  refine ⟨Y a,B a,weak_val a,ordinary_val a,ranks a,fun f => ⟨image f (ranks a),?_⟩⟩
  rw [← image f (ranks a),RelIso.symm_apply_apply]

theorem pair (a : Key) : toOrdinary (Y a).val.val = some (B a).val.val ∧
    toWeak (B a).val.val = some (Y a).val.val ∧ rho (Y a) = R (B a) := by
  rw [weak_val,ordinary_val];exact ⟨yb a,by_ a,ranks a⟩

theorem a4 : toOrdinary [1,4,2,6,4] = some R5TriAnchor.jump ∧
    toWeak R5TriAnchor.jump = some [1,4,2,6,4] := by
  have h := pair (.row 0 0)
  rw [Y,wrow_zero,R5PointWeak.Seam.entry_values (by decide : 1 ≤ 2),B,orow,Ord.M_zero,Ord.firstJ] at h
  exact ⟨h.1,h.2.1⟩

end R5Series.Program
